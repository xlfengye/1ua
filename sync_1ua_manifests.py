#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
1ua 仓库 manifest 自动补齐/对齐脚本（GitHub Actions 用）

规则:
  1. 读取分支里的 <appid>.lua，解析 setManifestid(depot, gid)。
  2. 排除共享仓库 / 运行库 / 系统 depot（sharedinstall、depotfromapp、
     systemdefined，以及 Steamworks Common Redistributables 228980 系列）。
  3. 对剩余的游戏真实 depot:
       - 缺少 <depot>_<gid>.manifest 就下载补齐；
       - 若已有 manifest 不在 Lua 的期望集合中（比如旧 gid、多余文件），
         在 PRUNE=true 时删除，做到和 Lua 完全对齐。
  4. 使用 GITHUB_TOKEN 通过 Git Data API 直接提交到对应的 AppID 分支，
     不拉取整个仓库。

环境变量:
  GITHUB_TOKEN        GitHub Actions 自动提供，需 contents: write
  GITHUB_REPOSITORY   默认 xlfengye/1ua
  GITHUB_API_URL      默认 https://api.github.com
  RAW_BASE            默认 https://raw.githubusercontent.com
  APPIDS              手动指定 AppID，逗号/空格分隔；留空则按 cursor 巡检
  LIMIT               本次最多处理分支数（默认 100）
  PRUNE               true/false，默认 true
  DRY_RUN             true 时只检查不提交，默认 false
  MANIFESTHUB_API_KEY 可选，CDN 下载失败时作为兜底
  CURSOR_FILE         默认 .cursor/state.json
"""
from __future__ import annotations

import base64
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import threading
import time
import zlib
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from urllib.parse import quote

os.environ.setdefault("PROTOCOL_BUFFERS_PYTHON_IMPLEMENTATION", "python")

import requests
import urllib3

urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)

try:
    from steam.core.manifest import DepotManifest
except Exception as exc:  # pragma: no cover
    print(f"[FATAL] 缺少 steam 依赖: {exc}", file=sys.stderr)
    raise

# ==================== 配置 ====================
REPO = os.environ.get("GITHUB_REPOSITORY", "xlfengye/1ua")
API_BASE = os.environ.get("GITHUB_API_URL", "https://api.github.com").rstrip("/")
RAW_BASE = os.environ.get("RAW_BASE", "https://raw.githubusercontent.com").rstrip("/")
TOKEN = os.environ.get("GITHUB_TOKEN", "").strip()


def env_bool(name: str, default: bool) -> bool:
    val = os.environ.get(name)
    if val is None or not val.strip():
        return default
    return val.strip().lower() in ("1", "true", "yes", "on")


DRY_RUN = env_bool("DRY_RUN", False)
PRUNE = env_bool("PRUNE", True)
MANIFESTHUB_API_KEY = os.environ.get("MANIFESTHUB_API_KEY", "").strip()
CURSOR_FILE = Path(os.environ.get("CURSOR_FILE", ".cursor/state.json"))

USER_AGENT = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36"
)
MANIFESTHUB_API = "https://api.manifesthub2.filegear-sg.me/manifest"

CONTENT_SERVER_TEMPLATES = [
    "https://cs.steampowered.com/depot/{depot_id}/manifest/{gid}/5/{code}",
    "https://content-origin.steampowered.com/depot/{depot_id}/manifest/{gid}/5/{code}",
    "https://content1.steampowered.com/depot/{depot_id}/manifest/{gid}/5/{code}",
    "https://content2.steampowered.com/depot/{depot_id}/manifest/{gid}/5/{code}",
    "https://content3.steampowered.com/depot/{depot_id}/manifest/{gid}/5/{code}",
    "https://content4.steampowered.com/depot/{depot_id}/manifest/{gid}/5/{code}",
    "https://content5.steampowered.com/depot/{depot_id}/manifest/{gid}/5/{code}",
    "https://content6.steampowered.com/depot/{depot_id}/manifest/{gid}/5/{code}",
]
KNOWN_STEAM_CDN_IPS = ["103.28.54.146", "103.28.54.137"]

MANIFEST_CODE_SOURCES = [
    ("manifestdex", "https://manifest.manifestdex.com/{gid}", "ManifestDeX/1.0"),
    ("wudrm", "http://gmrc.wudrm.com/manifest/{gid}", None),
    ("20770407", "https://20770407.xyz/manifest/{depot_id}/{gid}", None),
    ("opensteamtool", "https://manifest.opensteamtool.com/{gid}", None),
    ("steamrun", "https://manifest.steam.run/api/manifest/{gid}", None),
]

CODE_SOURCE_COOLDOWN = 60.0
_CODE_SOURCE_DEAD_UNTIL: dict[str, float] = {}
_CODE_SOURCE_LOCK = threading.Lock()

# Steamworks Common Redistributables（app 228980）系列共享 depot
STEAMWORKS_SHARED_MIN = 228980
STEAMWORKS_SHARED_MAX = 229020


def log(msg: str) -> None:
    print(msg, flush=True)


# ==================== GitHub API ====================
class GitHubError(RuntimeError):
    pass


class GitHubClient:
    def __init__(self, repo: str, token: str):
        self.repo = repo
        self.session = requests.Session()
        self.session.headers.update(
            {
                "Accept": "application/vnd.github+json",
                "X-GitHub-Api-Version": "2022-11-28",
                "User-Agent": USER_AGENT,
            }
        )
        if token:
            self.session.headers["Authorization"] = f"Bearer {token}"

    def _url(self, path: str) -> str:
        return f"{API_BASE}/repos/{self.repo}{path}"

    def request(self, method: str, path: str, **kwargs):
        url = self._url(path)
        for attempt in range(1, 4):
            try:
                resp = self.session.request(method, url, timeout=40, **kwargs)
            except requests.RequestException as exc:
                if attempt == 3:
                    raise GitHubError(f"{method} {path} 请求失败: {exc}") from exc
                time.sleep(attempt * 2)
                continue
            if resp.status_code in (403, 429):
                # 简易限流退避
                remaining = resp.headers.get("X-RateLimit-Remaining")
                reset = resp.headers.get("X-RateLimit-Reset")
                if remaining == "0" and reset and reset.isdigit():
                    wait = min(300, max(5, int(reset) - int(time.time()) + 2))
                else:
                    wait = attempt * 15
                if attempt < 3:
                    log(f"[warn] GitHub API {resp.status_code}，等待 {wait}s 重试: {method} {path}")
                    time.sleep(wait)
                    continue
            if resp.status_code >= 400:
                body = resp.text[:400]
                raise GitHubError(f"{method} {path} -> HTTP {resp.status_code}: {body}")
            if resp.status_code == 204:
                return None
            return resp.json()
        raise GitHubError(f"{method} {path} 重试耗尽")

    def get_ref(self, branch: str) -> dict:
        return self.request("GET", f"/git/ref/heads/{quote(branch, safe='')}")

    def get_commit(self, sha: str) -> dict:
        return self.request("GET", f"/git/commits/{sha}")

    def get_tree(self, branch: str) -> dict:
        return self.request("GET", f"/git/trees/{quote(branch, safe='')}?recursive=1")

    def raw_get(self, branch: str, path: str) -> requests.Response:
        url = f"{RAW_BASE}/{self.repo}/{quote(branch, safe='')}/{quote(path, safe='/')}"
        # 1ua 是公开仓库，raw 不需要也不应带 token（部分反代会拒绝带鉴权的 raw）
        headers = {"User-Agent": USER_AGENT}
        return requests.get(url, headers=headers, timeout=40, verify=False)

    def create_blob(self, data: bytes) -> str:
        payload = {
            "content": base64.b64encode(data).decode("ascii"),
            "encoding": "base64",
        }
        res = self.request("POST", f"/git/blobs", json=payload)
        return res["sha"]

    def create_tree(self, base_tree: str, additions: dict[str, bytes], deletions: list[str]):
        entries = []
        for path, data in sorted(additions.items()):
            blob_sha = self.create_blob(data)
            entries.append(
                {
                    "path": path,
                    "mode": "100644",
                    "type": "blob",
                    "sha": blob_sha,
                }
            )
        for path in sorted(deletions):
            entries.append(
                {
                    "path": path,
                    "mode": "100644",
                    "type": "blob",
                    "sha": None,
                }
            )
        res = self.request(
            "POST",
            "/git/trees",
            json={"base_tree": base_tree, "tree": entries},
        )
        return res["sha"]

    def create_commit(self, message: str, tree_sha: str, parents: list[str]) -> str:
        res = self.request(
            "POST",
            "/git/commits",
            json={"message": message, "tree": tree_sha, "parents": parents},
        )
        return res["sha"]

    def update_ref(self, branch: str, sha: str) -> None:
        self.request(
            "PATCH",
            f"/git/refs/heads/{quote(branch, safe='')}",
            json={"sha": sha, "force": False},
        )


# ==================== Lua 解析 ====================
def strip_lua_comment(line: str) -> str:
    quote_char = None
    i = 0
    while i < len(line):
        ch = line[i]
        if quote_char:
            if ch == "\\":
                i += 2
                continue
            if ch == quote_char:
                quote_char = None
        else:
            if ch in ("'", '"'):
                quote_char = ch
            elif ch == "-" and i + 1 < len(line) and line[i + 1] == "-":
                return line[:i]
        i += 1
    return line


def parse_lua(content: str) -> dict:
    manifest_map: dict[str, str] = {}
    keys: dict[str, str] = {}
    first_appid = None
    for raw in content.splitlines():
        line = strip_lua_comment(raw).strip()
        if not line:
            continue
        m_first = re.search(r"addappid\s*\(\s*(\d+)", line, re.IGNORECASE)
        if m_first and first_appid is None:
            first_appid = m_first.group(1)
        for m in re.finditer(
            r"addappid\s*\(\s*(\d+)\s*,\s*[01]\s*,\s*[\"']([0-9a-fA-F]{64})[\"']\s*\)",
            line,
            re.IGNORECASE,
        ):
            keys[m.group(1)] = m.group(2).lower()
        for m in re.finditer(
            r"setmanifestid\s*\(\s*(\d+)\s*,\s*[\"']?(\d+)[\"']?\s*(?:,\s*\d+\s*)?\)",
            line,
            re.IGNORECASE,
        ):
            manifest_map[m.group(1)] = m.group(2)
    return {
        "appid": first_appid,
        "manifests": manifest_map,
        "keys": keys,
    }


# ==================== 共享仓库过滤 ====================
def _truthy(val) -> bool:
    if val is None:
        return False
    if isinstance(val, bool):
        return val
    return str(val).strip().lower() not in ("", "0", "false", "no", "none")


def _normalize_depots(obj) -> dict:
    if not isinstance(obj, dict):
        return {}
    # 1ua 的 <appid>.json 使用 depot，单数；API 多为 depots
    depots = obj.get("depot") or obj.get("depots")
    if isinstance(depots, dict):
        return depots
    return {}


def fetch_api_depot_metadata(appid: str) -> dict:
    """从公开 API 获取 depots 元数据，合并品牌/共享标记。"""
    sources = [
        (
            "SteamCMD",
            f"https://api.steamcmd.net/v1/info/{appid}",
            lambda d: d.get("data", {}).get(str(appid), {}).get("depots", {}),
            {},
        ),
        (
            "9178666",
            f"https://api.9178666.xyz/cmd/{appid}",
            lambda d: d.get("data", {}).get(str(appid), {}).get("depots", {}),
            {"X-Client-Auth": "CaiGames-pvzcxw", "Accept": "application/json"},
        ),
        (
            "CaiGames",
            f"https://api.caigames.cn/api/app/{appid}",
            lambda d: d.get("data", {}).get("app", {}).get("depots", {}),
            {},
        ),
    ]
    for name, url, extractor, extra_headers in sources:
        headers = {"User-Agent": USER_AGENT}
        headers.update(extra_headers)
        try:
            resp = requests.get(url, headers=headers, timeout=15, verify=False)
            if resp.status_code != 200:
                continue
            data = resp.json()
            depots = extractor(data)
            if isinstance(depots, dict) and depots:
                return depots
        except Exception as exc:
            log(f"  [warn] 查询 {name} depot 元数据失败: {exc}")
    # Steam Store 兜底
    try:
        url = f"https://store.steampowered.com/api/appdetails?appids={appid}&l=english"
        resp = requests.get(url, headers={"User-Agent": USER_AGENT}, timeout=15, verify=False)
        if resp.status_code == 200:
            data = resp.json().get(str(appid), {})
            if data.get("success"):
                depots = data.get("data", {}).get("depots", {})
                if isinstance(depots, dict):
                    return depots
    except Exception as exc:
        log(f"  [warn] 查询 SteamStore depot 元数据失败: {exc}")
    return {}


def load_branch_metadata(appid: str, gh: GitHubClient, branch: str) -> dict:
    """优先读取分支里的 <appid>.json，缺失再查 API。"""
    depots: dict = {}
    try:
        resp = gh.raw_get(branch, f"{appid}.json")
        if resp.status_code == 200:
            data = resp.json()
            depots = _normalize_depots(data)
    except Exception as exc:
        log(f"  [warn] 读取 {branch}/{appid}.json 失败: {exc}")
    return depots


def shared_reason(depot_id: str, depot_info: dict | None, appid: str) -> str | None:
    """返回共享/系统 depot 的原因；返回 None 表示是游戏真实 depot。"""
    try:
        d_int = int(depot_id)
    except ValueError:
        return "非数字 depot"
    if STEAMWORKS_SHARED_MIN <= d_int <= STEAMWORKS_SHARED_MAX:
        return "Steamworks 共享运行库"
    if not isinstance(depot_info, dict):
        return None
    if _truthy(depot_info.get("sharedinstall")) or _truthy(depot_info.get("shared_install")):
        return "sharedinstall"
    # 注意：systemdefined 不等于共享仓库，有些游戏自己的 depot 也标了 systemdefined=1
    # （例如 CS 10 的 11、95），不能因此排除。
    from_app = depot_info.get("depotfromapp")
    if from_app and str(from_app) != str(appid):
        return f"depotfromapp={from_app}"
    config = depot_info.get("config")
    if isinstance(config, dict) and _truthy(config.get("sharedinstall")):
        return "config.sharedinstall"
    return None


# ==================== Manifest 下载/处理 ====================
def resolve_dns_doh(hostname: str) -> list[str]:
    doh_servers = [
        ("https://doh.alidns.com/dns-query?name={hostname}&type=A", {"Accept": "application/dns-json"}),
        ("https://doh.pub/dns-query?name={hostname}&type=A", {"Accept": "application/dns-json"}),
        ("https://cloudflare-dns.com/dns-query?name={hostname}&type=A", {"Accept": "application/dns-json"}),
        ("https://dns.google/resolve?name={hostname}&type=A", {"Accept": "application/dns-json"}),
    ]
    ips: list[str] = []
    for url_tpl, headers in doh_servers:
        try:
            resp = requests.get(
                url_tpl.format(hostname=hostname), timeout=5, headers=headers, verify=False
            )
            if resp.status_code == 200:
                for answer in resp.json().get("Answer", []):
                    if answer.get("type") == 1 and answer.get("data") not in ips:
                        ips.append(answer["data"])
        except Exception:
            continue
        if ips:
            break
    if not ips and ("steampowered.com" in hostname or "steamcontent.com" in hostname):
        ips = KNOWN_STEAM_CDN_IPS.copy()
    return ips


def create_steam_session() -> requests.Session:
    from requests.adapters import HTTPAdapter

    class DNSFallbackAdapter(HTTPAdapter):
        def __init__(self, dns_cache=None, *args, **kwargs):
            super().__init__(*args, **kwargs)
            self.dns_cache = dns_cache or {}

        def send(self, request, **kwargs):
            import socket

            hostname = urllib3.util.parse_url(request.url).host
            try:
                socket.getaddrinfo(hostname, 443)
                return super().send(request, **kwargs)
            except socket.gaierror:
                pass
            ip = self.dns_cache.get(hostname)
            if not ip:
                ips = resolve_dns_doh(hostname)
                if not ips:
                    raise socket.gaierror(f"无法解析域名: {hostname}")
                ip = ips[0]
                self.dns_cache[hostname] = ip
            new_url = request.url.replace(f"://{hostname}", f"://{ip}", 1)
            old_host = request.headers.get("Host", "")
            request.url = new_url
            request.headers["Host"] = hostname
            try:
                return super().send(request, **kwargs)
            finally:
                request.url = request.url.replace(f"://{ip}", f"://{hostname}", 1)
                if old_host:
                    request.headers["Host"] = old_host
                else:
                    request.headers.pop("Host", None)

    session = requests.Session()
    session.verify = False
    session.headers.update({"User-Agent": USER_AGENT})
    dns_cache = {}
    steam_hostnames = ["cs.steampowered.com", "content-origin.steampowered.com"] + [
        f"content{i}.steampowered.com" for i in range(1, 9)
    ]
    for host in steam_hostnames:
        dns_cache[host] = KNOWN_STEAM_CDN_IPS[0]
    adapter = DNSFallbackAdapter(dns_cache=dns_cache)
    session.mount("https://", adapter)
    session.mount("http://", adapter)
    return session


def fetch_manifest_code(gid: str, depot_id: str | None = None) -> str | None:
    now = time.monotonic()
    with _CODE_SOURCE_LOCK:
        for name in [n for n, until in _CODE_SOURCE_DEAD_UNTIL.items() if until <= now]:
            _CODE_SOURCE_DEAD_UNTIL.pop(name, None)
    for name, tpl, source_ua in MANIFEST_CODE_SOURCES:
        if name == "20770407" and not depot_id:
            continue
        with _CODE_SOURCE_LOCK:
            if _CODE_SOURCE_DEAD_UNTIL.get(name, 0.0) > time.monotonic():
                continue
        url = tpl.format(gid=gid, depot_id=depot_id or 0)
        headers = {"User-Agent": source_ua or USER_AGENT}
        try:
            resp = requests.get(url, timeout=15, verify=False, headers=headers)
            if resp.status_code == 200:
                code = resp.text.strip()
                if code and code.isdigit():
                    with _CODE_SOURCE_LOCK:
                        _CODE_SOURCE_DEAD_UNTIL.pop(name, None)
                    return code
        except Exception:
            pass
        with _CODE_SOURCE_LOCK:
            _CODE_SOURCE_DEAD_UNTIL[name] = time.monotonic() + CODE_SOURCE_COOLDOWN
    return None


def _manifest_filename_sort_key(name: str):
    return [(2, ord(c)) if c in "\\_" else (0, ord(c.lower())) for c in name]


def process_manifest_content(content: bytes, depot_id: str, keys: dict[str, str]) -> tuple[bytes, int]:
    manifest = DepotManifest(content)
    if manifest.metadata.filenames_encrypted:
        key_hex = keys.get(str(depot_id))
        if not key_hex:
            raise RuntimeError(f"缺少 depot {depot_id} 的解密密钥")
        manifest.decrypt_filenames(bytes.fromhex(key_hex))
    for mapping in manifest.payload.mappings:
        mapping.filename = mapping.filename.rstrip("\x00 \n\t")
        if mapping.linktarget:
            mapping.linktarget = mapping.linktarget.rstrip("\x00 \n\t")
        try:
            mapping.chunks.sort(key=lambda chunk: chunk.sha)
        except AttributeError:
            pass
    manifest.payload.mappings.sort(key=lambda m: _manifest_filename_sort_key(m.filename))
    manifest.signature.Clear()
    payload = manifest.payload.SerializeToString()
    manifest.metadata.crc_clear = zlib.crc32(
        struct.pack("<I", len(payload)) + payload
    ) & 0xFFFFFFFF
    out = manifest.serialize(compress=False)
    # 验证输出可以正常解析
    DepotManifest(out)
    return out, len(manifest.payload.mappings)


def download_cdn_manifest(depot_id: str, gid: str, keys: dict[str, str]) -> tuple[bytes | None, str]:
    code = fetch_manifest_code(gid, depot_id)
    if not code:
        return None, "所有取码源都失败"
    session = create_steam_session()
    last_err = ""
    try:
        for template in CONTENT_SERVER_TEMPLATES:
            url = template.format(depot_id=depot_id, gid=gid, code=code)
            try:
                resp = session.get(url, timeout=30)
                if resp.status_code != 200:
                    last_err = f"HTTP {resp.status_code}"
                    continue
                out, _ = process_manifest_content(resp.content, depot_id, keys)
                return out, "CDN"
            except Exception as exc:
                last_err = str(exc)
                continue
    finally:
        session.close()
    return None, f"CDN 下载失败: {last_err}"


def download_manifesthub_manifest(depot_id: str, gid: str) -> tuple[bytes | None, str]:
    if not MANIFESTHUB_API_KEY:
        return None, "未配置 MANIFESTHUB_API_KEY"
    url = f"{MANIFESTHUB_API}?apikey={MANIFESTHUB_API_KEY}&depotid={depot_id}&manifestid={gid}"
    for attempt in range(1, 4):
        try:
            resp = requests.get(url, headers={"User-Agent": USER_AGENT}, timeout=60, verify=False)
            if resp.status_code == 200 and len(resp.content) > 10:
                if resp.content[:1] in (b"<", b"{"):
                    return None, f"ManifestHub 返回非清单: {resp.text[:80]}"
                DepotManifest(resp.content)
                return resp.content, "ManifestHub"
            if resp.status_code == 429:
                time.sleep(attempt * 5)
                continue
        except Exception as exc:
            time.sleep(attempt * 3)
            last_err = str(exc)
    return None, "ManifestHub 失败"


def download_manifest(depot_id: str, gid: str, keys: dict[str, str]) -> tuple[bytes | None, str]:
    errors = []
    data, src = download_cdn_manifest(depot_id, gid, keys)
    if data:
        return data, src
    errors.append(src)
    data, src = download_manifesthub_manifest(depot_id, gid)
    if data:
        return data, src
    errors.append(src)
    return None, "；".join(errors)


# ==================== 单分支同步 ====================
def load_depot_keys_from_main(gh: GitHubClient) -> dict[str, str]:
    local = Path("depotkeys.json")
    content = None
    if local.exists():
        try:
            content = local.read_text(encoding="utf-8")
        except Exception:
            content = None
    if content is None:
        resp = gh.raw_get("main", "depotkeys.json")
        if resp.status_code == 200:
            content = resp.text
    if not content:
        return {}
    data = json.loads(content)
    if isinstance(data, dict) and isinstance(data.get("keys"), dict):
        data = data["keys"]
    if not isinstance(data, dict):
        return {}
    return {str(k): str(v).lower() for k, v in data.items() if isinstance(v, str)}


def sync_branch(gh: GitHubClient, branch: str, main_keys: dict[str, str], do_prune: bool) -> dict:
    result = {
        "branch": branch,
        "expected": [],
        "excluded": [],
        "missing": [],
        "stale": [],
        "added": [],
        "deleted": [],
        "status": "skip",
        "error": "",
    }
    if not branch.isdigit():
        result["error"] = "非数字分支，跳过"
        return result

    lua_resp = gh.raw_get(branch, f"{branch}.lua")
    if lua_resp.status_code == 404:
        result["status"] = "skip"
        result["error"] = "没有 <appid>.lua"
        return result
    if lua_resp.status_code != 200:
        result["error"] = f"读取 Lua HTTP {lua_resp.status_code}"
        return result
    parsed = parse_lua(lua_resp.text)
    manifest_map: dict[str, str] = parsed["manifests"]
    appid = branch

    tree = gh.get_tree(branch)
    entries = tree.get("tree", [])
    existing_manifests = set()
    for item in entries:
        if item.get("type") != "blob":
            continue
        name = item.get("path", "")
        if "/" not in name and re.fullmatch(r"\d+_\d+\.manifest", name):
            existing_manifests.add(name)

    meta = load_branch_metadata(appid, gh, branch)
    # 若元数据缺少这些 setManifestid 的 depot，查 API 补
    need_meta = [d for d in manifest_map if d not in meta]
    if need_meta:
        api_meta = fetch_api_depot_metadata(appid)
        for d, info in api_meta.items():
            meta.setdefault(str(d), info)

    expected_files = {}
    excluded = []
    for depot_id, gid in sorted(manifest_map.items(), key=lambda kv: int(kv[0])):
        reason = shared_reason(depot_id, meta.get(depot_id), appid)
        if reason:
            excluded.append({"depot": depot_id, "gid": gid, "reason": reason})
            continue
        if not gid or set(gid) == {"0"}:
            continue
        filename = f"{depot_id}_{gid}.manifest"
        expected_files[filename] = (depot_id, gid)

    result["expected"] = sorted(expected_files)
    result["excluded"] = excluded
    if not expected_files:
        result["status"] = "skip"
        result["error"] = "没有需要对齐的游戏清单（只找到共享仓库或 Lua 无 setManifestid）"
        return result

    missing_files = sorted(set(expected_files) - existing_manifests)
    stale_files = sorted(existing_manifests - set(expected_files)) if do_prune else []
    result["missing"] = missing_files
    result["stale"] = stale_files

    keys = dict(main_keys)
    keys.update(parsed["keys"])

    additions: dict[str, bytes] = {}
    failures = []
    if missing_files:
        # 先并发取 code + 下载，每个文件独立重试
        def task(fname: str):
            depot_id, gid = expected_files[fname]
            data, src = download_manifest(depot_id, gid, keys)
            return fname, data, src

        with ThreadPoolExecutor(max_workers=3) as pool:
            futures = [pool.submit(task, fname) for fname in missing_files]
            for fut in as_completed(futures):
                fname, data, src = fut.result()
                if data:
                    additions[fname] = data
                    log(f"  [get] {fname} ({len(data)/1024:.1f} KB, {src})")
                else:
                    failures.append((fname, src))

    if failures:
        result["status"] = "failed"
        result["error"] = "; ".join(f"{f}: {e}" for f, e in failures)
        # 有缺失没补齐时不做任何修改，避免删旧后缺文件
        return result

    if not additions and not stale_files:
        result["status"] = "ok"
        return result

    if DRY_RUN:
        result["added"] = sorted(additions)
        result["deleted"] = stale_files
        result["status"] = "dry-run"
        return result

    ref = gh.get_ref(branch)
    head_sha = ref["object"]["sha"]
    commit = gh.get_commit(head_sha)
    base_tree = commit["tree"]["sha"]
    msg_lines = [f"Sync manifests for {branch}.lua"]
    if additions:
        msg_lines.append(f"- add: {len(additions)} manifest(s)")
    if stale_files:
        msg_lines.append(f"- remove: {len(stale_files)} stale manifest(s)")
    msg_lines.append("Generated by manifest-sync workflow")
    new_tree = gh.create_tree(base_tree, additions, stale_files)
    new_commit = gh.create_commit("\n".join(msg_lines), new_tree, [head_sha])
    gh.update_ref(branch, new_commit)
    result["added"] = sorted(additions)
    result["deleted"] = stale_files
    result["status"] = "updated"
    return result


# ==================== 分支选择 ====================
def discover_numeric_branches() -> list[str]:
    url = f"https://github.com/{REPO}.git"
    proc = subprocess.run(
        ["git", "ls-remote", "--heads", url],
        capture_output=True,
        text=True,
        timeout=180,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"git ls-remote 失败: {proc.stderr[:400]}")
    branches = []
    for line in proc.stdout.splitlines():
        parts = line.split("\t", 1)
        if len(parts) != 2:
            continue
        ref = parts[1].strip()
        if not ref.startswith("refs/heads/"):
            continue
        name = ref[len("refs/heads/") :]
        if name.isdigit():
            branches.append(name)
    branches.sort(key=int)
    return branches


def select_branches(limit: int) -> list[str]:
    raw_appids = os.environ.get("APPIDS", "").strip()
    if raw_appids:
        seen = set()
        ordered = []
        for token in re.split(r"[\s,;，]+", raw_appids):
            token = token.strip()
            if token and token not in seen:
                seen.add(token)
                ordered.append(token)
        return ordered[:limit] if limit > 0 else ordered

    all_branches = discover_numeric_branches()
    if not all_branches:
        return []
    cursor = 0
    try:
        if CURSOR_FILE.exists():
            state = json.loads(CURSOR_FILE.read_text(encoding="utf-8"))
            cursor = int(state.get("next", 0)) % len(all_branches)
    except Exception:
        cursor = 0
    take = min(limit if limit > 0 else len(all_branches), len(all_branches))
    chosen = []
    idx = cursor
    while len(chosen) < take:
        chosen.append(all_branches[idx])
        idx = (idx + 1) % len(all_branches)
    CURSOR_FILE.parent.mkdir(parents=True, exist_ok=True)
    CURSOR_FILE.write_text(json.dumps({"next": idx}, ensure_ascii=False), encoding="utf-8")
    log(f"巡检游标: {cursor} -> {idx} / {len(all_branches)}，本次 {len(chosen)} 个分支")
    return chosen


# ==================== 主流程 ====================
def main() -> int:
    if not TOKEN and not DRY_RUN:
        log("[FATAL] 缺少 GITHUB_TOKEN，且不是 DRY_RUN")
        return 2
    limit_raw = os.environ.get("LIMIT", "100").strip()
    try:
        limit = int(limit_raw) if limit_raw else 100
    except ValueError:
        limit = 100
    branches = select_branches(limit)
    log(f"仓库: {REPO} | 模式: {'DRY_RUN' if DRY_RUN else 'APPLY'} | PRUNE={PRUNE} | 分支数={len(branches)}")
    gh = GitHubClient(REPO, TOKEN)
    main_keys = load_depot_keys_from_main(gh)
    log(f"main depotkeys 数量: {len(main_keys)}")

    results = []
    failed = 0
    updated = 0
    for i, branch in enumerate(branches, 1):
        log(f"\n[{i}/{len(branches)}] 分支 {branch}")
        try:
            res = sync_branch(gh, branch, main_keys, PRUNE)
        except Exception as exc:
            res = {
                "branch": branch,
                "expected": [],
                "excluded": [],
                "missing": [],
                "stale": [],
                "added": [],
                "deleted": [],
                "status": "failed",
                "error": f"{type(exc).__name__}: {exc}",
            }
        results.append(res)
        log(
            f"  => {res['status']} | expected={len(res['expected'])} excluded={len(res['excluded'])} "
            f"missing={len(res['missing'])} stale={len(res['stale'])} "
            f"added={len(res['added'])} deleted={len(res['deleted'])}"
        )
        if res.get("error"):
            log(f"  !! {res['error']}")
        if res["status"] == "failed":
            failed += 1
        elif res["status"] in ("updated", "dry-run"):
            updated += 1

    # GitHub Actions Step Summary
    summary_path = os.environ.get("GITHUB_STEP_SUMMARY", "")
    if summary_path:
        lines = [
            "## 1ua manifest 同步结果",
            "",
            f"- 仓库: {REPO}",
            f"- 模式: {'DRY_RUN' if DRY_RUN else 'APPLY'}，PRUNE={PRUNE}",
            f"- 处理分支: {len(branches)}，变更/待变更: {updated}，失败: {failed}",
            "",
            "| 分支 | 状态 | 期望 | 排除共享 | 缺失 | 旧/多余 | 新增 | 删除 | 说明 |",
            "|---|---|---:|---:|---:|---:|---:|---:|---|",
        ]
        for res in results:
            err = (res.get("error") or "").replace("|", "\\|").replace("\n", " ")[:160]
            lines.append(
                f"| {res['branch']} | {res['status']} | {len(res['expected'])} | "
                f"{len(res['excluded'])} | {len(res['missing'])} | {len(res['stale'])} | "
                f"{len(res['added'])} | {len(res['deleted'])} | {err} |"
            )
        Path(summary_path).write_text("\n".join(lines) + "\n", encoding="utf-8")

    log(f"\n完成: {len(branches)} 个分支，变更/待变更 {updated}，失败 {failed}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
