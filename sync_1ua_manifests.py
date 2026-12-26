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
import hashlib
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import threading
import time
import uuid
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
EXCLUDE_FILE = Path(os.environ.get("EXCLUDE_FILE", "game_lists_cache.json"))
FULL_SWEEP = env_bool("FULL_SWEEP", False)
GIT_MIRROR_DIR = os.environ.get("GIT_MIRROR_DIR", "").strip()
try:
    WORKERS = max(1, int(os.environ.get("WORKERS", "1") or "1"))
except ValueError:
    WORKERS = 1
PROTECTED_APPIDS: set[str] = set()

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


def load_excluded_appids() -> set[str]:
    """读取 game_lists_cache.json 中所有分组里的 AppID。"""
    if not EXCLUDE_FILE.exists():
        raise RuntimeError(f"缺少排除列表文件: {EXCLUDE_FILE}")
    data = json.loads(EXCLUDE_FILE.read_text(encoding="utf-8"))
    body = data.get("data", data) if isinstance(data, dict) else data
    out: set[str] = set()
    if isinstance(body, dict):
        for values in body.values():
            if isinstance(values, list):
                for value in values:
                    text = str(value).strip()
                    if text.isdigit():
                        out.add(text)
    elif isinstance(body, list):
        for value in body:
            text = str(value).strip()
            if text.isdigit():
                out.add(text)
    return out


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


# ==================== 最新 GID 获取 / Lua 更新 ====================
LATEST_API_SOURCES = [
    ("CaiGames", lambda appid: f"https://api.caigames.cn/api/app/{appid}"),
    ("SteamCMD", lambda appid: f"https://api.steamcmd.net/v1/info/{appid}"),
    ("SteamUI", lambda appid: f"https://steamui.com/api/get_appinfo.php?appid={appid}"),
    ("SteamStore", lambda appid: f"https://store.steampowered.com/api/appdetails?appids={appid}&l=english"),
]


def _gid_from_depot_info(depot_info: dict) -> str | None:
    if not isinstance(depot_info, dict):
        return None
    manifests = depot_info.get("manifests")
    if not isinstance(manifests, dict):
        return None
    manifest = manifests.get("public") or manifests.get("beta")
    if not isinstance(manifest, dict):
        return None
    gid = manifest.get("gid")
    if gid is not None and str(gid).isdigit():
        return str(gid)
    return None


def fetch_latest_depot_manifest(appid: str) -> tuple[dict[str, str], str]:
    """从多个 API 源获取该 AppID 最新的 depot → manifest gid。"""
    for name, url_func in LATEST_API_SOURCES:
        url = url_func(appid)
        try:
            resp = requests.get(url, headers={"User-Agent": USER_AGENT}, timeout=15, verify=False)
            if resp.status_code != 200:
                continue
            result: dict[str, str] = {}
            if name in ("CaiGames", "SteamCMD"):
                data = resp.json()
                if name == "CaiGames":
                    depots = data.get("data", {}).get("app", {}).get("depots", {})
                else:
                    depots = data.get("data", {}).get(str(appid), {}).get("depots", {})
                if isinstance(depots, dict):
                    for depot_id, depot_info in depots.items():
                        if str(depot_id).isdigit():
                            gid = _gid_from_depot_info(depot_info)
                            if gid:
                                result[str(depot_id)] = gid
            elif name == "SteamUI":
                import vdf

                data = vdf.loads(resp.text)

                def extract(obj, current_depot=None):
                    out = {}
                    if isinstance(obj, dict):
                        if "manifests" in obj and "public" in obj["manifests"]:
                            gid = obj["manifests"]["public"].get("gid")
                            if gid and current_depot:
                                out[str(current_depot)] = str(gid)
                        for k, v in obj.items():
                            if str(k).isdigit():
                                out.update(extract(v, str(k)))
                            else:
                                out.update(extract(v, current_depot))
                    elif isinstance(obj, list):
                        for item in obj:
                            out.update(extract(item, current_depot))
                    return out

                result = extract(data)
            elif name == "SteamStore":
                data = resp.json()
                app_data = data.get(str(appid), {})
                if app_data.get("success"):
                    depots = app_data.get("data", {}).get("depots", {})
                    if isinstance(depots, dict):
                        for depot_id, depot_info in depots.items():
                            if str(depot_id).isdigit():
                                gid = _gid_from_depot_info(depot_info)
                                if gid:
                                    result[str(depot_id)] = gid
            if result:
                return result, name
        except Exception:
            continue
    return {}, ""


def _lua_command(line: str) -> tuple[str | None, str | None]:
    code = strip_lua_comment(line).strip()
    if not code:
        return None, None
    m = re.match(r"addappid\s*\(\s*(\d+)", code, re.IGNORECASE)
    if m:
        return "add", m.group(1)
    m = re.match(r"setmanifestid\s*\(\s*(\d+)\s*,", code, re.IGNORECASE)
    if m:
        return "set", m.group(1)
    return None, None


def regenerate_lua_latest(content: str, latest_map: dict[str, str]):
    """只替换已有 setManifestid 的旧 gid，保留其余行原样，避免无意义改写或新增未知 depot。"""
    existing = parse_lua(content)["manifests"]
    target_map = dict(existing)
    for depot_id, gid in latest_map.items():
        depot_text = str(depot_id)
        gid_text = str(gid)
        if depot_text.isdigit() and gid_text.isdigit() and set(gid_text) != {"0"}:
            target_map[depot_text] = gid_text

    lines = content.split("\n")
    output: list[str] = []
    emitted: set[str] = set()
    changed_depots: set[str] = set()
    for line in lines:
        typ, depot_id = _lua_command(line)
        if typ == "set" and depot_id in target_map:
            new_gid = target_map[depot_id]
            old_gid = existing.get(depot_id)
            m_gid = re.search(r"setmanifestid\s*\(\s*\d+\s*,\s*[\"']?(\d+)", strip_lua_comment(line), re.IGNORECASE)
            line_gid = m_gid.group(1) if m_gid else None
            if depot_id in emitted:
                # 去掉重复的 setManifestid 行
                changed_depots.add(depot_id)
                continue
            if line_gid == new_gid:
                output.append(line)
            else:
                indent = line[: len(line) - len(line.lstrip())]
                output.append(f'{indent}setManifestid({depot_id}, "{new_gid}")')
                changed_depots.add(depot_id)
            emitted.add(depot_id)
            continue

        output.append(line)

    # 保留没有对应 addappid 行的旧 setManifestid
    for depot_id, gid in existing.items():
        if depot_id not in emitted:
            output.append(f'setManifestid({depot_id}, "{target_map.get(depot_id, gid)}")')
            emitted.add(depot_id)
            changed_depots.add(depot_id)

    new_content = "\n".join(output)
    new_map = parse_lua(new_content)["manifests"]
    changes = []
    for depot_id in sorted(changed_depots, key=lambda x: int(x) if x.isdigit() else 0):
        old_gid = existing.get(depot_id)
        new_gid = new_map.get(depot_id)
        if old_gid != new_gid:
            changes.append((depot_id, old_gid, new_gid))
    return new_content, changes, new_map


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


def iter_manifest_codes(gid: str, depot_id: str | None = None):
    """依次产出每个可用取码源的 (源名, code)。

    某个源返回了数字 code 但被 Steam CDN 判 401 时，只跳过这个 code、继续尝试
    下一个取码源；不要因为一次 401 就把整个源全局冷却，避免误伤其他 gid。
    """
    now = time.monotonic()
    with _CODE_SOURCE_LOCK:
        for name in [n for n, until in _CODE_SOURCE_DEAD_UNTIL.items() if until <= now]:
            _CODE_SOURCE_DEAD_UNTIL.pop(name, None)
    seen_codes: set[str] = set()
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
                    if code not in seen_codes:
                        seen_codes.add(code)
                        yield name, code
                    continue
        except Exception:
            pass
        with _CODE_SOURCE_LOCK:
            _CODE_SOURCE_DEAD_UNTIL[name] = time.monotonic() + CODE_SOURCE_COOLDOWN


def fetch_manifest_code(gid: str, depot_id: str | None = None) -> str | None:
    for _, code in iter_manifest_codes(gid, depot_id):
        return code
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
    session = create_steam_session()
    errors: list[str] = []
    got_code = False
    try:
        for source_name, code in iter_manifest_codes(gid, depot_id):
            got_code = True
            for template in CONTENT_SERVER_TEMPLATES:
                url = template.format(depot_id=depot_id, gid=gid, code=code)
                try:
                    resp = session.get(url, timeout=30)
                    if resp.status_code in (401, 403):
                        errors.append(f"{source_name}: HTTP {resp.status_code}")
                        # 该取码源返回的 code 被 CDN 拒绝，直接换下一个取码源。
                        break
                    if resp.status_code != 200:
                        errors.append(f"{source_name}: HTTP {resp.status_code}")
                        continue
                    out, _ = process_manifest_content(resp.content, depot_id, keys)
                    return out, "CDN"
                except Exception as exc:
                    errors.append(f"{source_name}: {exc}")
                    continue
    finally:
        session.close()
    if not got_code:
        return None, "所有取码源都失败"
    # 错误去重后保留最后几条，避免一条失败里拼接过多重复信息。
    uniq_errors = list(dict.fromkeys(errors))
    return None, f"CDN 下载失败: {'; '.join(uniq_errors[-6:])}"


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


# ==================== Git 镜像快速模式 ====================
def run_git(mirror: str, args: list[str], env: dict | None = None, timeout: int = 180) -> subprocess.CompletedProcess:
    cmd = ["git", f"--git-dir={mirror}"] + args
    proc = subprocess.run(cmd, capture_output=True, env=env, timeout=timeout)
    if proc.returncode != 0:
        detail = proc.stderr.decode("utf-8", "replace").strip()[:400]
        raise RuntimeError(f"git {' '.join(args[:3])} 失败: {detail}")
    return proc


def git_list_manifest_files(mirror: str, branch: str) -> set[str]:
    proc = run_git(mirror, ["ls-tree", "-r", "--name-only", f"refs/heads/{branch}"])
    out = set()
    for name in proc.stdout.decode("utf-8", "replace").splitlines():
        if "/" not in name and re.fullmatch(r"\d+_\d+\.manifest", name):
            out.add(name)
    return out


def git_write_blob(mirror: str, data: bytes) -> str:
    store = f"blob {len(data)}\0".encode("ascii") + data
    sha = hashlib.sha1(store).hexdigest()
    obj = Path(mirror) / "objects" / sha[:2] / sha[2:]
    if not obj.exists():
        obj.parent.mkdir(parents=True, exist_ok=True)
        tmp = obj.with_name(f"{sha[2:]}.{uuid.uuid4().hex}.tmp")
        tmp.write_bytes(zlib.compress(store))
        os.replace(tmp, obj)
    return sha


def git_commit_branch(
    mirror: str,
    branch: str,
    additions: dict[str, bytes],
    deletions: list[str],
    message: str,
) -> str:
    env = os.environ.copy()
    env.setdefault("GIT_AUTHOR_NAME", "manifest-sync-bot")
    env.setdefault("GIT_AUTHOR_EMAIL", "manifest-sync-bot@users.noreply.github.com")
    env.setdefault("GIT_COMMITTER_NAME", env["GIT_AUTHOR_NAME"])
    env.setdefault("GIT_COMMITTER_EMAIL", env["GIT_AUTHOR_EMAIL"])
    idx = Path(tempfile.gettempdir()) / f"1ua-idx-{branch}-{uuid.uuid4().hex}"
    env["GIT_INDEX_FILE"] = str(idx)
    wt_dir = Path(tempfile.mkdtemp(prefix=f"1ua-wt-{branch}-"))
    env["GIT_WORK_TREE"] = str(wt_dir)
    try:
        run_git(mirror, ["read-tree", f"refs/heads/{branch}"], env=env)
        for path, data in additions.items():
            blob = git_write_blob(mirror, data)
            run_git(mirror, ["update-index", "--add", "--cacheinfo", f"100644,{blob},{path}"], env=env)
        for path in deletions:
            run_git(mirror, ["update-index", "--force-remove", path], env=env)
        tree = run_git(mirror, ["write-tree"], env=env).stdout.decode().strip()
        parent = run_git(mirror, ["rev-parse", f"refs/heads/{branch}"]).stdout.decode().strip()
        commit = run_git(mirror, ["commit-tree", tree, "-p", parent, "-m", message], env=env).stdout.decode().strip()
        run_git(mirror, ["update-ref", f"refs/heads/{branch}", commit])
        return commit
    finally:
        for p in (idx, Path(str(idx) + ".lock")):
            try:
                p.unlink()
            except FileNotFoundError:
                pass
        shutil.rmtree(wt_dir, ignore_errors=True)


def git_push_branches(mirror: str, branches: list[str]) -> list[tuple[str, str]]:
    if not branches:
        return []
    failed: list[tuple[str, str]] = []
    batch = ["git", f"--git-dir={mirror}", "push", "--porcelain", "origin"]
    batch += [f"refs/heads/{b}:refs/heads/{b}" for b in branches]
    try:
        proc = subprocess.run(batch, capture_output=True, text=True, timeout=900)
    except Exception as exc:
        proc = None
        failed = [(b, f"push 异常: {exc}") for b in branches]
    if proc is not None and proc.returncode == 0:
        return []
    if proc is not None:
        log(f"  [warn] 批量 push 失败，改为逐个分支重试: {(proc.stderr or proc.stdout)[:300]}")
    for b in branches:
        try:
            p = subprocess.run(
                ["git", f"--git-dir={mirror}", "push", "--porcelain", "origin", f"refs/heads/{b}:refs/heads/{b}"],
                capture_output=True,
                text=True,
                timeout=300,
            )
        except Exception as exc:
            failed.append((b, f"{type(exc).__name__}: {exc}"))
            continue
        if p.returncode != 0:
            failed.append((b, (p.stderr or p.stdout)[:240]))
    return failed


def sync_branch(gh: GitHubClient, branch: str, main_keys: dict[str, str], do_prune: bool) -> dict:
    result = {
        "branch": branch,
        "expected": [],
        "excluded": [],
        "missing": [],
        "stale": [],
        "added": [],
        "deleted": [],
        "lua_updated": False,
        "lua_changes": [],
        "lua_source": "",
        "status": "skip",
        "error": "",
    }
    if not branch.isdigit():
        result["error"] = "非数字分支，跳过"
        return result
    if branch in PROTECTED_APPIDS:
        result["status"] = "protected"
        result["error"] = "在 game_lists_cache.json 排除列表，整分支跳过"
        return result

    lua_resp = gh.raw_get(branch, f"{branch}.lua")
    if lua_resp.status_code == 404:
        result["status"] = "skip"
        result["error"] = "没有 <appid>.lua"
        return result
    if lua_resp.status_code != 200:
        result["error"] = f"读取 Lua HTTP {lua_resp.status_code}"
        return result
    lua_text = lua_resp.text
    appid = branch

    latest_map, latest_source = fetch_latest_depot_manifest(appid)
    new_lua_text = lua_text
    lua_changes = []
    if latest_map:
        new_lua_text, lua_changes, _ = regenerate_lua_latest(lua_text, latest_map)
        result["lua_source"] = latest_source
    else:
        result["lua_warning"] = "未从 API 获取到最新 gid，保留旧 Lua"
    lua_changed = new_lua_text != lua_text
    result["lua_updated"] = lua_changed
    result["lua_changes"] = lua_changes

    parsed = parse_lua(new_lua_text)
    manifest_map: dict[str, str] = parsed["manifests"]

    if GIT_MIRROR_DIR:
        existing_manifests = git_list_manifest_files(GIT_MIRROR_DIR, branch)
    else:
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

    all_additions = dict(additions)
    if lua_changed:
        all_additions[f"{branch}.lua"] = new_lua_text.encode("utf-8")

    if not all_additions and not stale_files:
        result["status"] = "ok"
        return result

    if DRY_RUN:
        result["added"] = sorted(all_additions)
        result["deleted"] = stale_files
        result["status"] = "dry-run"
        return result

    msg_lines = [f"Sync manifests/lua for {branch}.lua"]
    if lua_changed:
        msg_lines.append(f"- update: {branch}.lua (latest manifest gid, {len(lua_changes)} depot changed)")
    if additions:
        msg_lines.append(f"- add: {len(additions)} manifest(s)")
    if stale_files:
        msg_lines.append(f"- remove: {len(stale_files)} stale manifest(s)")
    msg_lines.append("Generated by manifest-sync workflow")
    message = "\n".join(msg_lines)
    if GIT_MIRROR_DIR:
        git_commit_branch(GIT_MIRROR_DIR, branch, all_additions, stale_files, message)
    else:
        ref = gh.get_ref(branch)
        head_sha = ref["object"]["sha"]
        commit = gh.get_commit(head_sha)
        base_tree = commit["tree"]["sha"]
        new_tree = gh.create_tree(base_tree, all_additions, stale_files)
        new_commit = gh.create_commit(message, new_tree, [head_sha])
        gh.update_ref(branch, new_commit)
    result["added"] = sorted(all_additions)
    result["deleted"] = stale_files
    result["status"] = "updated"
    return result


# ==================== 分支选择 ====================
def discover_numeric_branches() -> list[str]:
    branches = []
    if GIT_MIRROR_DIR:
        refs = run_git(GIT_MIRROR_DIR, ["for-each-ref", "--format=%(refname:short)", "refs/heads"])
        for name in refs.stdout.decode("utf-8", "replace").splitlines():
            name = name.strip()
            if name.isdigit():
                branches.append(name)
        branches.sort(key=int)
        return branches
    url = f"https://github.com/{REPO}.git"
    proc = subprocess.run(
        ["git", "ls-remote", "--heads", url],
        capture_output=True,
        text=True,
        timeout=180,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"git ls-remote 失败: {proc.stderr[:400]}")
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
        if FULL_SWEEP:
            shard_total = max(1, int(os.environ.get("SHARD_TOTAL", "1") or "1"))
            shard_index = int(os.environ.get("SHARD_INDEX", "0") or "0") % shard_total
            if shard_total > 1:
                ordered = [b for i, b in enumerate(ordered) if i % shard_total == shard_index]
        return ordered[:limit] if limit > 0 else ordered

    all_branches = discover_numeric_branches()
    if not all_branches:
        return []
    if FULL_SWEEP:
        shard_total = max(1, int(os.environ.get("SHARD_TOTAL", "1") or "1"))
        shard_index = int(os.environ.get("SHARD_INDEX", "0") or "0") % shard_total
        if shard_total > 1:
            all_branches = [b for i, b in enumerate(all_branches) if i % shard_total == shard_index]
        chosen = all_branches if limit <= 0 else all_branches[:limit]
        log(
            f"全量模式: 筛选后 {len(all_branches)} 个，"
            f"shard={shard_index}/{shard_total}，本次 {len(chosen)} 个"
        )
        return chosen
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
    global PROTECTED_APPIDS
    if not TOKEN and not DRY_RUN:
        log("[FATAL] 缺少 GITHUB_TOKEN，且不是 DRY_RUN")
        return 2
    try:
        PROTECTED_APPIDS = load_excluded_appids()
    except Exception as exc:
        log(f"[FATAL] 读取排除列表失败: {exc}")
        return 2
    log(f"排除列表(game_lists_cache.json): {len(PROTECTED_APPIDS)} 个 AppID，整分支跳过")

    limit_raw = os.environ.get("LIMIT", "100").strip()
    try:
        limit = int(limit_raw) if limit_raw else 100
    except ValueError:
        limit = 100
    if FULL_SWEEP and os.environ.get("LIMIT", "").strip() in ("", "0"):
        limit = 0
    if GIT_MIRROR_DIR and not Path(GIT_MIRROR_DIR).exists():
        log(f"[FATAL] GIT_MIRROR_DIR 不存在: {GIT_MIRROR_DIR}")
        return 2
    branches = select_branches(limit)
    log(
        f"仓库: {REPO} | 模式: {'DRY_RUN' if DRY_RUN else 'APPLY'} | PRUNE={PRUNE} | "
        f"FULL={FULL_SWEEP} | mirror={'yes' if GIT_MIRROR_DIR else 'no'} | "
        f"workers={WORKERS} | 分支数={len(branches)}"
    )
    gh = GitHubClient(REPO, TOKEN)
    main_keys = load_depot_keys_from_main(gh)
    log(f"main depotkeys 数量: {len(main_keys)}")

    results = []
    failed = 0
    updated = 0
    protected = 0
    lua_updated = 0
    push_failed = 0
    pending_push: list[str] = []
    push_batch = max(1, int(os.environ.get("PUSH_BATCH", "30") or "30"))

    def push_pending():
        nonlocal pending_push, push_failed
        if not pending_push or not GIT_MIRROR_DIR:
            return
        batch = pending_push
        pending_push = []
        log(f"[push] 推送 {len(batch)} 个分支: {','.join(batch[:8])}{'...' if len(batch) > 8 else ''}")
        errs = git_push_branches(GIT_MIRROR_DIR, batch)
        if errs:
            push_failed += len(errs)
            for b, err in errs[:10]:
                log(f"  [push-fail] {b}: {err}")
            if len(errs) > 10:
                log(f"  [push-fail] 另有 {len(errs)-10} 个分支推送失败")

    def handle_result(idx: int, branch: str, res: dict):
        nonlocal failed, updated, protected, lua_updated
        results.append(res)
        if res.get("lua_updated"):
            lua_updated += 1
        if res["status"] == "failed":
            failed += 1
        elif res["status"] in ("updated", "dry-run"):
            updated += 1
        elif res["status"] == "protected":
            protected += 1
        if res["status"] == "updated" and GIT_MIRROR_DIR:
            pending_push.append(branch)
            if len(pending_push) >= push_batch:
                push_pending()
        if not FULL_SWEEP:
            log(f"\n[{idx}/{len(branches)}] 分支 {branch}")
            log(
                f"  => {res['status']} | expected={len(res['expected'])} excluded={len(res['excluded'])} "
                f"missing={len(res['missing'])} stale={len(res['stale'])} "
                f"added={len(res['added'])} deleted={len(res['deleted'])} lua_updated={res.get('lua_updated', False)}"
            )
            if res.get("lua_changes"):
                log("  lua: " + ", ".join(f"{d}:{o}->{n}" for d, o, n in res["lua_changes"][:10]))
            if res.get("lua_warning"):
                log(f"  !! {res['lua_warning']}")
            if res.get("error"):
                log(f"  !! {res['error']}")
        else:
            if idx % 100 == 0 or res["status"] in ("failed", "updated"):
                log(
                    f"[{idx}/{len(branches)}] {branch}: {res['status']} "
                    f"lua={bool(res.get('lua_updated'))} added={len(res['added'])} deleted={len(res['deleted'])}"
                    + (f" err={res.get('error', '')[:100]}" if res.get("error") else "")
                )

    def run_one(branch: str) -> dict:
        try:
            return sync_branch(gh, branch, main_keys, PRUNE)
        except Exception as exc:
            return {
                "branch": branch,
                "expected": [],
                "excluded": [],
                "missing": [],
                "stale": [],
                "added": [],
                "deleted": [],
                "lua_updated": False,
                "lua_changes": [],
                "lua_source": "",
                "status": "failed",
                "error": f"{type(exc).__name__}: {exc}",
            }

    if WORKERS > 1 and len(branches) > 1:
        with ThreadPoolExecutor(max_workers=WORKERS) as pool:
            future_map = {pool.submit(run_one, b): b for b in branches}
            done = 0
            for fut in as_completed(future_map):
                branch = future_map[fut]
                done += 1
                try:
                    res = fut.result()
                except Exception as exc:
                    res = {
                        "branch": branch,
                        "expected": [],
                        "excluded": [],
                        "missing": [],
                        "stale": [],
                        "added": [],
                        "deleted": [],
                        "lua_updated": False,
                        "lua_changes": [],
                        "lua_source": "",
                        "status": "failed",
                        "error": f"{type(exc).__name__}: {exc}",
                    }
                handle_result(done, branch, res)
    else:
        for i, branch in enumerate(branches, 1):
            handle_result(i, branch, run_one(branch))
    push_pending()

    # GitHub Actions Step Summary
    summary_path = os.environ.get("GITHUB_STEP_SUMMARY", "")
    if summary_path:
        lines = [
            "## 1ua manifest / Lua 同步结果",
            "",
            f"- 仓库: {REPO}",
            f"- 模式: {'DRY_RUN' if DRY_RUN else 'APPLY'}，PRUNE={PRUNE}，FULL_SWEEP={FULL_SWEEP}",
            f"- 处理分支: {len(branches)}，变更/待变更: {updated}，失败: {failed}，"
            f"排除保护: {protected}，Lua 更新: {lua_updated}，push 失败: {push_failed}",
            "",
            "| 分支 | 状态 | 期望 | 排除共享 | 缺失 | 旧/多余 | 新增 | 删除 | Lua更新 | 说明 |",
            "|---|---|---:|---:|---:|---:|---:|---:|---|---|",
        ]
        rows = results if len(results) <= 300 else results[:300]
        for res in rows:
            err = (res.get("error") or "").replace("|", "\\|").replace("\n", " ")[:160]
            lines.append(
                f"| {res['branch']} | {res['status']} | {len(res['expected'])} | "
                f"{len(res['excluded'])} | {len(res['missing'])} | {len(res['stale'])} | "
                f"{len(res['added'])} | {len(res['deleted'])} | "
                f"{'yes' if res.get('lua_updated') else ''} | {err} |"
            )
        if len(results) > len(rows):
            lines.append(f"\n> 表格仅显示前 {len(rows)} 个分支，共 {len(results)} 个。")
        Path(summary_path).write_text("\n".join(lines) + "\n", encoding="utf-8")

    log(
        f"\n完成: {len(branches)} 个分支，变更/待变更 {updated}，失败 {failed}，"
        f"排除保护 {protected}，Lua 更新 {lua_updated}，push 失败 {push_failed}"
    )
    return 1 if (failed or push_failed) else 0


if __name__ == "__main__":
    sys.exit(main())
