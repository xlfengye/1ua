#!/usr/bin/env python3
import os, sys, re, json, time, hashlib, zlib, struct, subprocess, threading, shutil
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, ProcessPoolExecutor, as_completed
import requests, urllib3
urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)
from steam.core.manifest import DepotManifest, ContentManifestMetadata
import sync_1ua_manifests as s1

REPO = os.environ.get("GITHUB_REPOSITORY", "xlfengye/1ua")
MIRROR = os.environ.get("GIT_MIRROR_DIR", ".mirror.git")
SHARD = int(os.environ.get("SHARD_INDEX", "0"))
SHARD_TOTAL = int(os.environ.get("SHARD_TOTAL", "20"))
MAX_BRANCHES = int(os.environ.get("MAX_BRANCHES", "0") or "0")
ONLY_BRANCH = os.environ.get("ONLY_BRANCH", "").strip()
DRY_RUN = os.environ.get("DRY_RUN", "").lower() in ("1", "true", "yes")
BRANCH_CHUNK = int(os.environ.get("BRANCH_CHUNK", "150"))
FETCH_THREADS = int(os.environ.get("FETCH_THREADS", "32"))
CONVERT_WORKERS = int(os.environ.get("CONVERT_WORKERS", str(min(4, os.cpu_count() or 2))))
TAIL_BYTES = 1024
RAW_BASE = "https://raw.githubusercontent.com"
JSD_BASE = "https://cdn.jsdelivr.net/gh"
META_MAGIC = struct.pack("<I", 0x1f4812be)
SIG_MAGIC = struct.pack("<I", 0x1b81b817)
END_MAGIC = struct.pack("<I", 0x32c415ab)
UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/120.0.0.0 Safari/537.36"

def log(msg):
    print(msg, flush=True)

_tl = threading.local()
def get_sess():
    s = getattr(_tl, "s", None)
    if s is None:
        s = requests.Session()
        s.verify = False
        s.headers.update({"User-Agent": UA, "Accept-Encoding": "identity"})
        _tl.s = s
    return s

def http_lua(branch):
    urls = [f"{RAW_BASE}/{REPO}/{branch}/{branch}.lua", f"{JSD_BASE}/{REPO}@{branch}/{branch}.lua"]
    for url in urls:
        for attempt in range(1, 5):
            try:
                r = get_sess().get(url, timeout=20)
                if r.status_code == 200:
                    return r.text
                if r.status_code == 404:
                    return None
                if r.status_code in (429, 500, 502, 503, 504):
                    time.sleep(0.4 * attempt)
                    continue
            except Exception:
                time.sleep(0.4 * attempt)
    return None

def http_full(branch, name):
    urls = [f"{RAW_BASE}/{REPO}/{branch}/{name}", f"{JSD_BASE}/{REPO}@{branch}/{name}"]
    last = ""
    for url in urls:
        for attempt in range(1, 6):
            try:
                r = get_sess().get(url, timeout=45)
                if r.status_code == 200 and len(r.content) > 10:
                    return r.content
                if r.status_code == 404:
                    return None
                last = f"HTTP {r.status_code}"
                time.sleep(0.4 * attempt)
            except Exception as exc:
                last = str(exc)
                time.sleep(0.5 * attempt)
    return None

def classify_tail(tail):
    try:
        if not tail.endswith(END_MAGIC):
            return "need_full"
        sigpos = tail.rfind(SIG_MAGIC)
        if sigpos < 0:
            return "need_full"
        siglen = struct.unpack_from("<I", tail, sigpos + 4)[0]
        if sigpos + 8 + siglen != len(tail) - 4:
            return "need_full"
        metapos = tail.rfind(META_MAGIC, 0, sigpos)
        if metapos < 0:
            return "need_full"
        metalen = struct.unpack_from("<I", tail, metapos + 4)[0]
        if metapos + 8 + metalen != sigpos:
            return "need_full"
        md = ContentManifestMetadata()
        md.ParseFromString(tail[metapos + 8:sigpos])
        if md.filenames_encrypted or siglen > 0 or md.crc_clear == 0:
            return "need_full"
        return "ok"
    except Exception:
        return "need_full"

def http_tail(branch, name):
    url = f"{RAW_BASE}/{REPO}/{branch}/{name}"
    last = ""
    for attempt in range(1, 6):
        try:
            r = get_sess().get(url, headers={"Range": f"bytes=-{TAIL_BYTES}"}, timeout=25)
            if r.status_code == 206:
                cls = classify_tail(r.content)
                return cls, None, ""
            if r.status_code == 200:
                return "need_full", r.content, "range-ignored"
            if r.status_code == 404:
                return "missing", None, "404"
            last = f"HTTP {r.status_code}"
            time.sleep(0.4 * attempt)
        except Exception as exc:
            last = str(exc)
            time.sleep(0.5 * attempt)
    return "need_full", None, last

KEY_RE = re.compile(r"addappid\s*\(\s*(\d+)\s*,\s*[01]\s*,\s*[\"']([0-9a-fA-F]{64})[\"']", re.I)
SET_RE = re.compile(r"setmanifestid\s*\(\s*(\d+)\s*,\s*[\"']?(\d+)[\"']?", re.I)
MAN_RE = re.compile(r"^(\d+)_(\d+)\.manifest$")

def parse_lua(txt):
    keys = {}
    for m in KEY_RE.finditer(txt):
        keys[m.group(1)] = m.group(2).lower()
    sets = {}
    for m in SET_RE.finditer(txt):
        gid = m.group(2)
        if gid and set(gid) != {"0"}:
            sets[m.group(1)] = gid
    return keys, sets

def load_keys():
    keys = {}
    def merge_file(path):
        try:
            raw = json.load(open(path, "r", encoding="utf-8"))
        except Exception:
            return 0
        if isinstance(raw, dict) and isinstance(raw.get("keys"), dict):
            raw = raw["keys"]
        if not isinstance(raw, dict):
            return 0
        n = 0
        for k, v in raw.items():
            sk = str(k)
            if not sk.isdigit() or not isinstance(v, str):
                continue
            sv = v.strip().lower()
            if len(sv) == 64 and all(c in "0123456789abcdef" for c in sv):
                keys[sk] = sv
                n += 1
        return n
    for p in ["depotkeys.json", "sudama_keys.json"]:
        if os.path.exists(p):
            n = merge_file(p)
            log(f"KEYS {p} entries={n} total={len(keys)}")
    return keys

def git_batch(oids):
    if not oids:
        return []
    inp = "".join(x + "\n" for x in oids).encode()
    p = subprocess.run(["git", f"--git-dir={MIRROR}", "cat-file", "--batch"],
                       input=inp, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    data = p.stdout
    out = []
    i = 0
    for _ in oids:
        j = data.find(b"\n", i)
        if j < 0:
            raise RuntimeError("bad cat-file header")
        header = data[i:j].decode().split()
        i = j + 1
        if len(header) < 3 or header[1] == "missing":
            out.append(None)
            continue
        size = int(header[2])
        body = data[i:i + size]
        i += size + 1
        out.append((header[1], body))
    return out

def parse_tree(body):
    entries = []
    i = 0
    while i < len(body):
        sp = body.index(b" ", i)
        nul = body.index(b"\0", sp)
        mode = body[i:sp].decode()
        name = body[sp + 1:nul].decode("utf-8", "replace")
        sha = body[nul + 1:nul + 21].hex()
        entries.append((mode, name, sha))
        i = nul + 21
    return entries

def git_write_obj(typ, data):
    header = f"{typ} {len(data)}\0".encode()
    store = header + data
    sha = hashlib.sha1(store).hexdigest()
    objpath = Path(MIRROR) / "objects" / sha[:2] / sha[2:]
    if not objpath.exists():
        objpath.parent.mkdir(parents=True, exist_ok=True)
        tmp = objpath.with_name(f"{sha[2:]}.{os.getpid()}.{threading.get_ident()}.tmp")
        tmp.write_bytes(zlib.compress(store))
        os.replace(tmp, objpath)
    return sha

def sort_key_name(name):
    return [(2, c) if c in "\\_" else (0, c.lower()) for c in name]

def convert_worker(args):
    content, key_hex = args
    try:
        m = DepotManifest(content)
        if m.metadata.filenames_encrypted:
            if not key_hex:
                return (False, None, "missing key")
            m.decrypt_filenames(bytes.fromhex(key_hex))
        for mapping in m.payload.mappings:
            mapping.filename = mapping.filename.rstrip("\x00 \n\t")
            if mapping.linktarget:
                mapping.linktarget = mapping.linktarget.rstrip("\x00 \n\t")
            try:
                mapping.chunks.sort(key=lambda c: c.sha)
            except Exception:
                pass
        m.payload.mappings.sort(key=lambda x: sort_key_name(x.filename))
        m.signature.Clear()
        payload = m.payload.SerializeToString()
        m.metadata.crc_clear = zlib.crc32(struct.pack("<I", len(payload)) + payload) & 0xffffffff
        out = m.serialize(compress=False)
        if out == content:
            return (True, None, "")
        return (True, out, "")
    except Exception as exc:
        return (False, None, f"{type(exc).__name__}: {exc}")

def inspect_worker(task):
    b, name, depot, key, mode, sha, old_sha = task
    cls, data, err = http_tail(b, name)
    return (b, name, depot, key, mode, sha, cls, data, err)

def full_worker(item):
    b, name, depot, key, mode, sha, preloaded = item
    data = preloaded if preloaded else http_full(b, name)
    return (b, name, depot, key, mode, sha, data)

def missing_worker(item):
    b, name, depot, key, gid = item
    try:
        data, src = s1.download_cdn_manifest(depot, gid, {depot: key})
        return (b, name, depot, key, gid, data, src)
    except Exception as exc:
        return (b, name, depot, key, gid, None, f"{type(exc).__name__}: {exc}")

def push_branches(branches):
    if not branches or DRY_RUN:
        return []
    failed = []
    def run_push(bs, timeout=900):
        cmd = ["git", f"--git-dir={MIRROR}", "push", "--porcelain", "origin"]
        cmd += [f"refs/heads/{b}:refs/heads/{b}" for b in bs]
        try:
            p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
            if p.returncode == 0:
                return True, ""
            return False, (p.stderr or p.stdout)[-300:]
        except Exception as exc:
            return False, f"{type(exc).__name__}: {exc}"
    ok, err = run_push(branches)
    if ok:
        return []
    log(f"PUSH_BATCH_RETRY n={len(branches)} err={err[:160]}")
    ok, err = run_push(branches)
    if ok:
        return []
    for i in range(0, len(branches), 25):
        sub = branches[i:i + 25]
        ok, err = run_push(sub, timeout=300)
        if not ok:
            for b in sub:
                ok2, err2 = run_push([b], timeout=180)
                if not ok2:
                    failed.append((b, err2))
    return failed

def main():
    t0 = time.time()
    log(f"START shard={SHARD}/{SHARD_TOTAL} chunk={BRANCH_CHUNK} threads={FETCH_THREADS} workers={CONVERT_WORKERS} dry={DRY_RUN}")
    global_keys = load_keys()
    cache = json.load(open("game_lists_cache.json", "r", encoding="utf-8"))
    data = cache.get("data", {}) if isinstance(cache, dict) else {}
    skip = set()
    if isinstance(data, dict):
        for v in data.values():
            if isinstance(v, list):
                skip.update(str(x) for x in v)
    log(f"SKIP_SET {len(skip)}")
    out = subprocess.check_output(
        ["git", f"--git-dir={MIRROR}", "for-each-ref", "--format=%(refname:short) %(objectname)", "refs/heads"],
        text=True,
    )
    refs = {}
    for line in out.splitlines():
        if not line.strip():
            continue
        b, sha = line.split(None, 1)
        if b.isdigit():
            refs[b] = sha
    all_branches = sorted([b for b in refs if b not in skip], key=lambda x: (int(x), x))
    if ONLY_BRANCH:
        branches = [x.strip() for x in ONLY_BRANCH.split(",") if x.strip() in refs and x.strip() not in skip]
    else:
        branches = all_branches[SHARD::SHARD_TOTAL]
        if MAX_BRANCHES > 0:
            branches = branches[:MAX_BRANCHES]
    log(f"BRANCHES selected={len(branches)} all_numeric_nonskip={len(all_branches)}")

    # read commit + root tree entries only for selected branches
    commits = git_batch([refs[b] for b in branches])
    tree_shas = []
    for item in commits:
        if not item:
            tree_shas.append(None)
            continue
        body = item[1]
        m = next((ln for ln in body.split(b"\n") if ln.startswith(b"tree ")), None)
        tree_shas.append(m.split()[1].decode() if m else None)
    uniq_trees = sorted(set(x for x in tree_shas if x))
    trees = git_batch(uniq_trees)
    tree_map = {}
    for tsha, item in zip(uniq_trees, trees):
        if item:
            tree_map[tsha] = parse_tree(item[1])
    tree_by_branch = {}
    tree_sha_by_branch = {}
    for b, tsha in zip(branches, tree_shas):
        tree_by_branch[b] = tree_map.get(tsha, [])
        tree_sha_by_branch[b] = tsha

    stats = {"branches": 0, "lua_fail": 0, "branches_changed": 0, "files_existing": 0, "already_ok": 0,
             "converted": 0, "missing_added": 0, "missing_fail": 0, "skip_nokey": 0,
             "tail_err": 0, "full_fail": 0, "convert_fail": 0, "push_fail": 0, "commit_fail": 0}

    pool = ProcessPoolExecutor(max_workers=CONVERT_WORKERS)
    existing_cache = {}   # old blob sha -> (None if unchanged | new blob sha)
    missing_cache = {}    # (depot, gid) -> (None if failed | new blob sha)
    stats["cache_existing_hits"] = 0
    stats["cache_missing_hits"] = 0
    chunk_no = 0
    for ci in range(0, len(branches), BRANCH_CHUNK):
        chunk = branches[ci:ci + BRANCH_CHUNK]
        chunk_no += 1
        tc = time.time()
        # 1) fetch Lua
        with ThreadPoolExecutor(max_workers=min(FETCH_THREADS, len(chunk) or 1)) as ex:
            lua_map = dict(zip(chunk, ex.map(http_lua, chunk)))
        plans = {}
        existing_tasks = []
        missing_tasks = []
        additions = {}
        for b in chunk:
            lua = lua_map.get(b)
            if not lua:
                stats["lua_fail"] += 1
                continue
            lua_keys, sets = parse_lua(lua)
            keys = dict(global_keys)
            keys.update(lua_keys)
            entries = tree_by_branch.get(b, [])
            entries_by_name = {}
            existing_man = {}
            for mode, name, sha in entries:
                entries_by_name[name] = (mode, sha)
                mm = MAN_RE.match(name)
                if mm:
                    existing_man[name] = (mode, sha)
            adds = {}
            additions[b] = adds
            cands = []
            for name, (mode, sha) in existing_man.items():
                depot = name.split("_", 1)[0]
                key = keys.get(depot)
                if not key:
                    stats["skip_nokey"] += 1
                    continue
                cands.append((name, depot, key, mode, sha))
                if sha in existing_cache:
                    ns = existing_cache[sha]
                    if ns:
                        adds[name] = ns
                    stats["cache_existing_hits"] += 1
                else:
                    existing_tasks.append((b, name, depot, key, mode, sha, sha))
            miss = []
            for depot, gid in sets.items():
                name = f"{depot}_{gid}.manifest"
                key = keys.get(depot)
                if not key:
                    stats["skip_nokey"] += 1
                    continue
                if name in existing_man:
                    continue
                miss.append((name, depot, key, gid))
                mk = (depot, gid)
                if mk in missing_cache:
                    ns = missing_cache[mk]
                    if ns:
                        adds[name] = ns
                    stats["cache_missing_hits"] += 1
                else:
                    missing_tasks.append((b, name, depot, key, gid))
            plans[b] = {"existing": cands, "missing": miss, "parent": refs[b], "entries": entries, "tsha": tree_sha_by_branch.get(b)}
            stats["branches"] += 1
            stats["files_existing"] += len(cands)
        # 2) tail check existing (only blobs not yet seen in this shard)
        need_full = []
        if existing_tasks:
            with ThreadPoolExecutor(max_workers=min(FETCH_THREADS, len(existing_tasks))) as ex:
                for res in ex.map(inspect_worker, existing_tasks):
                    b, name, depot, key, mode, sha, cls, data, err = res
                    if cls == "ok":
                        existing_cache[sha] = None
                        stats["already_ok"] += 1
                    elif cls == "missing":
                        stats["tail_err"] += 1
                    else:
                        if err:
                            stats["tail_err"] += 1
                        need_full.append((b, name, depot, key, mode, sha, data))
        # 3) full fetch for need_full
        full_items = []
        if need_full:
            with ThreadPoolExecutor(max_workers=min(FETCH_THREADS, len(need_full))) as ex:
                for res in ex.map(full_worker, need_full):
                    b, name, depot, key, mode, sha, data = res
                    if data:
                        full_items.append((b, name, depot, key, mode, sha, data))
                    else:
                        stats["full_fail"] += 1
                        log(f"FULL_FAIL {b} {name}")
        # 4) convert in process pool
        if full_items:
            args = [(x[6], x[3]) for x in full_items]
            results = list(pool.map(convert_worker, args, chunksize=1))
            for item, (ok, outdata, err) in zip(full_items, results):
                b, name, depot, key, mode, sha, data = item
                if not ok:
                    # 原始 blob 损坏/不完整时，回退到 CDN 重新获取并规范化
                    mm = MAN_RE.match(name)
                    gid = mm.group(2) if mm else ""
                    fb = missing_worker((b, name, depot, key, gid)) if gid else None
                    if fb and fb[5]:
                        newsha = git_write_obj("blob", fb[5])
                        additions[b][name] = newsha
                        existing_cache[sha] = newsha
                        stats["converted"] += 1
                        log(f"CONVERT_FALLBACK_CDN {b} {name} bytes={len(fb[5])} orig_err={err}")
                        continue
                    stats["convert_fail"] += 1
                    log(f"CONVERT_FAIL {b} {name} {err}")
                    continue
                if outdata is None:
                    existing_cache[sha] = None
                    stats["already_ok"] += 1
                    continue
                newsha = git_write_obj("blob", outdata)
                additions[b][name] = newsha
                existing_cache[sha] = newsha
                stats["converted"] += 1
        # 5) download missing (dedupe by depot,gid across the whole shard)
        if missing_tasks:
            unique = {}
            for b, name, depot, key, gid in missing_tasks:
                mk = (depot, gid)
                if mk not in unique:
                    unique[mk] = (b, name, depot, key, gid, [])
                unique[mk][5].append((b, name))
            uniq_list = list(unique.values())
            with ThreadPoolExecutor(max_workers=min(12, len(uniq_list))) as ex:
                for (b, name, depot, key, gid, targets), res in zip(uniq_list, ex.map(
                        missing_worker, [(x[0], x[1], x[2], x[3], x[4]) for x in uniq_list])):
                    rb, rname, rdepot, rkey, rgid, data, src = res
                    mk = (rdepot, rgid)
                    if not data:
                        missing_cache[mk] = None
                        stats["missing_fail"] += len(targets)
                        log(f"MISSING_FAIL {rdepot}_{rgid} {str(src)[:160]}")
                        continue
                    newsha = git_write_obj("blob", data)
                    missing_cache[mk] = newsha
                    for tb, tname in targets:
                        if tb in additions:
                            additions[tb][tname] = newsha
                    stats["missing_added"] += len(targets)
                    log(f"MISSING_ADDED {rdepot}_{rgid} bytes={len(data)} branches={len(targets)} src={src}")
        # 6) build commits
        commits_to_push = []
        ref_updates = []
        for b, adds in additions.items():
            if not adds:
                continue
            plan = plans[b]
            if DRY_RUN:
                stats["branches_changed"] += 1
                continue
            entries = plan["entries"]
            seen = set()
            new_entries = []
            for mode, name, sha in entries:
                if name in adds:
                    sha = adds[name]
                    seen.add(name)
                new_entries.append((mode, name, sha))
            for name, sha in adds.items():
                if name not in seen:
                    new_entries.append(("100644", name, sha))
            def tkey(e):
                mode, name, sha = e
                bb = name.encode("utf-8")
                return bb + (b"/" if mode in ("40000", "040000") else b"")
            new_entries.sort(key=tkey)
            tcontent = b"".join(
                f"{mode} ".encode() + name.encode("utf-8") + b"\0" + bytes.fromhex(sha)
                for mode, name, sha in new_entries
            )
            try:
                new_tsha = git_write_obj("tree", tcontent)
                old_tsha = plan["tsha"]
                if new_tsha == old_tsha:
                    continue
                ts = int(time.time())
                ident = "manifest-sync-bot <manifest-sync-bot@users.noreply.github.com>"
                msg = f"Decrypt and normalize manifests for {b}\n"
                cdata = (
                    f"tree {new_tsha}\nparent {plan['parent']}\n"
                    f"author {ident} {ts} +0000\ncommitter {ident} {ts} +0000\n\n{msg}"
                ).encode()
                new_csha = git_write_obj("commit", cdata)
                ref_updates.append(f"update refs/heads/{b} {new_csha} {plan['parent']}\n")
                commits_to_push.append(b)
                stats["branches_changed"] += 1
            except Exception as exc:
                stats["commit_fail"] += 1
                log(f"COMMIT_FAIL {b} {type(exc).__name__}: {exc}")
        if ref_updates and not DRY_RUN:
            p = subprocess.run(["git", f"--git-dir={MIRROR}", "update-ref", "--stdin"],
                               input="".join(ref_updates), text=True, capture_output=True)
            if p.returncode != 0:
                stats["commit_fail"] += len(commits_to_push)
                log(f"UPDATE_REF_FAIL {p.stderr[-200:]}")
                commits_to_push = []
            else:
                failed = push_branches(commits_to_push)
                if failed:
                    stats["push_fail"] += len(failed)
                    log(f"PUSH_FAIL count={len(failed)} sample={failed[:3]}")
        if chunk_no % 5 == 0 or ci + BRANCH_CHUNK >= len(branches):
            log(f"PROGRESS shard={SHARD} chunk={chunk_no} branches={min(ci+len(chunk),len(branches))}/{len(branches)} "
                f"changed={stats['branches_changed']} conv={stats['converted']} add={stats['missing_added']} "
                f"ok={stats['already_ok']} fail={stats['push_fail']+stats['convert_fail']+stats['full_fail']+stats['missing_fail']} "
                f"elapsed={time.time()-t0:.0f}s")
        # cleanup memory
        del additions, plans, existing_tasks, missing_tasks, need_full, full_items, commits_to_push, ref_updates
    pool.shutdown()
    log("SHARD_DONE " + json.dumps(stats, ensure_ascii=False) + f" elapsed={time.time()-t0:.0f}s")

if __name__ == "__main__":
    main()
