"""Phase 15 overnight driver: health gate, PID ledger, live-clean target lock,
5-gate auto-PR packaging and crash-proof checkpointing for the math firehose.

Single-threaded, stdlib only, < 150 MiB RSS.  Subcommands:

    init                     create the overnight dirs and an empty PID ledger
    health                   RAM / R: space gate -> concurrency decision (JSON)
    pids add --pid P --cmd C [--wave W]
    pids list
    pids reap [--wave W]
    lock --n 12 --wave W     live-check the next pool entries, vendor the clean
                             statements, write locked.json + tried ledger
    gate --candidate F --ci-outcome J [--open-pr] [--target ID]
                             the 5 auto-PR gates; --open-pr packages the winner
                             byte-identically on dp1x/open-math-agents and opens
                             the upstream PR (capped, spaced, halt-on-reject)
    checkpoint --wave W --message M --paths P1 P2 ...
                             append to PROGRESS.md, commit the given paths and
                             push feat/math-firehose

Nothing here kills processes by image name: `pids reap` verifies both the PID and
the recorded process start time (and command-line hint) before `taskkill /T /F`.
"""

from __future__ import annotations

import argparse
import base64
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
SALVO = REPO / "math-firehose" / "salvo" / "overnight-2026-12-21"
SCRATCH = Path(os.environ.get("FIREHOSE_SCRATCH") or r"R:\firehose")
PIDS = SCRATCH / "pids.json"
UPSTREAM = "lefttosolve2/open-math-agents"
FORK = "dp1x/open-math-agents"
BRANCH = "feat/math-firehose"
CI_REPO = "dp1x/frontier"
PR_CAP = 25
PR_SPACING_S = 20


def now_iso() -> str:
    return datetime.now(timezone.utc).isoformat()


def sh(args, cwd=None, check=True, timeout=None, input_text=None):
    proc = subprocess.run(
        [str(a) for a in args], cwd=str(cwd) if cwd else None,
        text=True, encoding="utf-8", errors="strict", capture_output=True,
        timeout=timeout, input=input_text)
    if check and proc.returncode != 0:
        raise RuntimeError(
            f"{' '.join(map(str, args))} exited {proc.returncode}: "
            f"{(proc.stderr or proc.stdout).strip()[:1200]}")
    return proc


def gh_json(*args):
    proc = sh(["gh", *args])
    return json.loads(proc.stdout or "null")


def read_json(path, default=None):
    try:
        return json.loads(Path(path).read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return default


def write_json(path, payload):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(path.name + f".tmp{os.getpid()}")
    tmp.write_text(json.dumps(payload, indent=1, ensure_ascii=False) + "\n",
                   encoding="utf-8")
    tmp.replace(path)


# --------------------------------------------------------------------------
# health
# --------------------------------------------------------------------------

def _ps(command: str) -> str:
    return sh(["powershell", "-NoProfile", "-Command", command]).stdout


def free_ram_gb() -> float:
    out = _ps("(Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory")
    return round(int(out.strip()) / 1048576, 2)


def drive_free_gb(letter: str) -> float:
    out = _ps(f"(Get-PSDrive {letter}).Free")
    return round(int(out.strip()) / 1073741824, 2)


def scratch_size_mb() -> float:
    if not SCRATCH.exists():
        return 0.0
    total = 0
    for p in SCRATCH.rglob("*"):
        try:
            if p.is_file():
                total += p.stat().st_size
        except OSError:
            continue
    return round(total / 1048576, 1)


def health_report() -> dict:
    ram = free_ram_gb()
    r_free = drive_free_gb("R")
    used = scratch_size_mb()
    if ram >= 3.5 and used <= 512:
        concurrency, action = 12, "spawn"
    elif ram >= 2.0:
        concurrency, action = 6, "throttle"
    else:
        concurrency, action = 0, "pause"
    return {"ts": now_iso(), "ram_free_gb": ram, "r_free_gb": r_free,
            "r_firehose_mb": used, "concurrency": concurrency,
            "action": action, "cap_ok": used <= 512}


# --------------------------------------------------------------------------
# PID ledger
# --------------------------------------------------------------------------

def _proc_info(pid: int):
    out = _ps(
        "Get-CimInstance Win32_Process -Filter 'ProcessId=%d' | "
        "ForEach-Object { @{ pid = $_.ProcessId; "
        "start = $_.CreationDate.ToString('o'); cmd = $_.CommandLine } | "
        "ConvertTo-Json -Compress }" % pid)
    out = out.strip()
    if not out:
        return None
    return json.loads(out)


def ledger_load() -> list:
    return read_json(PIDS, []) or []


def ledger_save(entries: list) -> None:
    write_json(PIDS, entries)


def pids_add(pid: int, cmd_hint: str, wave: int | None) -> dict:
    info = _proc_info(pid)
    if info is None:
        raise SystemExit(f"pids: no live process {pid}")
    entry = {"pid": int(pid), "start_time_iso": info["start"],
             "cmd_hint": cmd_hint, "wave": wave, "status": "running",
             "recorded_at": now_iso()}
    entries = ledger_load()
    entries.append(entry)
    ledger_save(entries)
    return entry


def pids_reap(wave: int | None = None) -> dict:
    entries = ledger_load()
    result = {"checked": 0, "reaped": 0, "already_gone": 0,
              "stale_pid_reuse": 0, "skipped": 0, "details": []}
    for entry in entries:
        if entry.get("status") != "running":
            continue
        if wave is not None and entry.get("wave") != wave:
            continue
        result["checked"] += 1
        pid = int(entry["pid"])
        info = _proc_info(pid)
        if info is None:
            entry["status"] = "already_gone"
            result["already_gone"] += 1
            continue
        same_start = info["start"] == entry["start_time_iso"]
        hint = str(entry.get("cmd_hint") or "")
        same_cmd = (not hint) or (hint in (info.get("cmd") or ""))
        if not (same_start and same_cmd):
            entry["status"] = "stale_pid_reuse"
            entry["observed"] = info
            result["stale_pid_reuse"] += 1
            result["details"].append({"pid": pid, "action": "refused"})
            continue
        proc = sh(["taskkill", "/PID", str(pid), "/T", "/F"], check=False)
        entry["status"] = "reaped"
        entry["reaped_at"] = now_iso()
        entry["kill_output"] = (proc.stdout or proc.stderr).strip()[:300]
        result["reaped"] += 1
        result["details"].append({"pid": pid, "action": "killed",
                                  "start": info["start"]})
    ledger_save(entries)
    return result


# --------------------------------------------------------------------------
# target lock
# --------------------------------------------------------------------------

TRIED = REPO / "math-firehose" / "ledgers" / "overnight-tried.jsonl"


def tried_ids() -> set:
    ids = set()
    if TRIED.is_file():
        for line in TRIED.read_text(encoding="utf-8", errors="replace").splitlines():
            try:
                ids.add(json.loads(line).get("id"))
            except json.JSONDecodeError:
                continue
    return ids


def record_tried(entry: dict) -> None:
    TRIED.parent.mkdir(parents=True, exist_ok=True)
    with TRIED.open("a", encoding="utf-8") as handle:
        handle.write(json.dumps(entry, ensure_ascii=False) + "\n")


def fetch_statement(pid: str, dest: Path) -> bool:
    if dest.is_file():
        return True
    path = f"statements/{pid}.lean"
    proc = sh(["gh", "api", f"repos/{UPSTREAM}/contents/{path}"], check=False)
    if proc.returncode != 0:
        return False
    payload = json.loads(proc.stdout)
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(base64.b64decode(payload["content"].replace("\n", "")))
    return True


PROOFS_INDEX = SCRATCH / "api-cache" / "proofs-index.json"
PROOFS_INDEX_TTL_S = 7200


def proofs_index(force: bool = False, max_age_s: float = PROOFS_INDEX_TTL_S) -> set:
    """Names under upstream proofs/ (cached; one trees API call when stale)."""
    cached = read_json(PROOFS_INDEX, {})
    if (not force and cached
            and time.time() - float(cached.get("fetched_at") or 0) < max_age_s):
        return set(cached.get("proofs") or [])
    head = gh_json("api", f"repos/{UPSTREAM}/commits/main")["sha"]
    root = gh_json("api", f"repos/{UPSTREAM}/git/trees/{head}")
    sha = next(e["sha"] for e in root["tree"]
               if e["path"] == "proofs" and e["type"] == "tree")
    sub = gh_json("api", f"repos/{UPSTREAM}/git/trees/{sha}")
    proofs = [e["path"] for e in sub["tree"] if e["type"] == "blob"]
    write_json(PROOFS_INDEX, {"fetched_at": time.time(), "head": head,
                             "proofs": proofs})
    return set(proofs)


def already_on_main(target: str, kind: str) -> bool:
    """True when the exact submission file already exists on upstream main.

    Fail CLOSED: a lookup error other than a definitive 404 retries with
    backoff and then raises, so an unattended wave never mistakes throttling
    for 'not solved'.
    """
    path = f"proofs/{target}.lean"
    if kind == "reduction":
        path = f"reductions/{target}.lean"
        proc = sh(["gh", "api", f"repos/{UPSTREAM}/contents/{path}"], check=False)
        if proc.returncode == 0:
            return True
        if "404" in (proc.stderr or "") or "Not Found" in (proc.stderr or ""):
            return False
        raise RuntimeError(f"dedup lookup failed for {path}: {proc.stderr[:300]}")
    try:
        return f"{target}.lean" in proofs_index(max_age_s=1200)
    except Exception:
        pass
    for attempt in range(4):
        proc = sh(["gh", "api", f"repos/{UPSTREAM}/contents/{path}"], check=False)
        if proc.returncode == 0:
            return True
        err = (proc.stderr or proc.stdout or "").strip()
        if "404" in err or "Not Found" in err:
            return False
        time.sleep(30 * (2 ** attempt))
    raise RuntimeError(f"dedup lookup failed for {path} after retries")


def cmd_lock(args) -> int:
    sys.path.insert(0, str(REPO / "math-firehose"))
    import triage

    health = health_report()
    if health["action"] == "pause":
        print(json.dumps(health))
        print("lock: RAM below 2.0 GB, not locking targets", file=sys.stderr)
        return 3
    pool = read_json(REPO / "math-firehose" / "queues" / "pool-overnight.json",
                     {}).get("pool") or []
    solved = set(read_json(SCRATCH / "api-cache" / "solved.json", []) or [])
    tried = tried_ids()
    wave_dir = SCRATCH / f"wave-{args.wave}"
    wave_dir.mkdir(parents=True, exist_ok=True)
    locked = read_json(wave_dir / "locked.json", []) or []
    have = {e["id"] for e in locked}
    n = min(args.n, health["concurrency"] or 6)
    cache = SCRATCH / "api-cache"
    checked = 0
    new_locked = 0
    for entry in pool:
        if new_locked >= n:
            break
        pid = entry["id"]
        if pid in have or pid in tried or pid in solved:
            continue
        checked += 1
        try:
            if already_on_main(pid, "proof"):
                record_tried({"id": pid, "wave": args.wave,
                              "outcome": "already_on_main"})
                print(f"drop {pid}: already_on_main (merged proof exists)")
                continue
        except Exception as exc:
            record_tried({"id": pid, "wave": args.wave,
                          "outcome": "dedup_unknown", "error": str(exc)[:300]})
            print(f"drop {pid}: dedup lookup unknown ({exc})")
            continue
        try:
            res = triage.live_target_check(pid, cache_dir=str(cache))
        except Exception as exc:  # fail closed, never assume clean
            print(f"lock: {pid} live-check error {exc!r:.200}", file=sys.stderr)
            time.sleep(30)
            continue
        record = {"id": pid, "size": entry.get("size"), "checked_at": now_iso(),
                  "verdict": res["verdict"], "reasons": res["reasons"]}
        if res["verdict"] == "clean":
            dest = REPO / "math-firehose" / "lean" / "oma" / "statements" / f"{pid}.lean"
            record["statement_vendored"] = fetch_statement(pid, dest)
            record_tried({"id": pid, "wave": args.wave, "outcome": "locked"})
            locked.append(record)
            have.add(pid)
            new_locked += 1
            print(f"LOCKED {pid} ({entry.get('size')}B)")
        else:
            record["dropped"] = True
            locked.append(record)
            record_tried({"id": pid, "wave": args.wave,
                          "outcome": "contested", "reasons": res["reasons"]})
            print(f"drop {pid}: {res['reasons']}")
        if checked % 10 == 0:
            write_json(wave_dir / "locked.json", locked)
    write_json(wave_dir / "locked.json", locked)
    clean = [e["id"] for e in locked if not e.get("dropped")]
    print(json.dumps({"wave": args.wave, "clean": clean,
                      "checked": checked, "health": health}, indent=1))
    return 0


# --------------------------------------------------------------------------
# 5-gate auto-PR
# --------------------------------------------------------------------------

TYPE_OF_RE = re.compile(r"type_of%\s*@\s*([A-Za-z0-9_.'«»]+)")
H_DECL_RE = re.compile(r"(?:^|\.)H\d+$")
AXIOM_OK = {"propext", "Classical.choice", "Quot.sound"}


def lint_candidate(path: Path) -> list:
    sys.path.insert(0, str(REPO / "math-firehose"))
    import lint
    return [f"{v.path}:{v.line}: banned '{v.token}'" for v in lint.lint_file(path)]


def gate_semantics(text: str, target: str, kind: str) -> list:
    problems = []
    sol = re.search(r"(?m)^\s*theorem\s+(?:OMA\.)?solution\b", text)
    dis = re.search(r"(?m)^\s*theorem\s+(?:OMA\.)?disproof\b", text)
    if kind == "proof":
        if not sol or dis:
            problems.append(f"expected exactly one theorem solution (got solution={bool(sol)}, disproof={bool(dis)})")
    elif kind == "disproof":
        if not dis or sol:
            problems.append(f"expected exactly one theorem disproof (got solution={bool(sol)}, disproof={bool(dis)})")
    if kind != "reduction":
        refs = TYPE_OF_RE.findall(text)
        if not refs:
            problems.append("no type_of% pin to the literal target")
        for ref in refs:
            # A ref equal to the target is the pin itself, even when the
            # target is an H node (reduction targets are H nodes by design;
            # only pinning *some other* H is the loophole).
            if H_DECL_RE.search(ref) and ref != target:
                problems.append(f"H-loophole: type_of% references hypothesis {ref}")
            elif ref != target:
                problems.append(f"type_of% references {ref}, not the literal target {target}")
        if kind == "proof" and not re.search(
                r"theorem\s+(?:OMA\.)?solution\s*:\s*type_of%", text):
            problems.append("OMA.solution is not pinned with type_of%")
        if kind == "disproof" and not re.search(
                r"theorem\s+(?:OMA\.)?disproof\s*:\s*¬?\s*\(?type_of%", text):
            problems.append("OMA.disproof is not ¬(type_of% ...)")
    if kind == "reduction":
        hyps = re.findall(r"(?m)^\s*def\s+(H\d+)\s*:\s*Prop\s*:=\s*(.+)$", text)
        if len(hyps) < 2:
            problems.append(f"reduction needs 2-4 hypotheses, got {len(hyps)}")
        names = [h[0] for h in hyps]
        for name, body in hyps:
            for other in names:
                if other != name and re.search(rf"\b{other}\b", body):
                    problems.append(f"{name} mentions {other}")
            if re.search(r"\bmain\b", body):
                problems.append(f"{name} mentions main")
        main_match = re.search(r"theorem\s+main\s*:(.*?):=", text, re.S)
        if main_match is None:
            problems.append("reduction has no theorem main")
        elif target and target not in main_match.group(1):
            problems.append(
                f"reduction main does not mention the target {target}")
        for name, body in hyps:
            if body.strip() in ("True", "trivial", "by trivial"):
                problems.append(f"weak reduction: {name} is trivial")
    return problems


def gate_ci(ci_outcome: dict, candidate_id: str) -> list:
    problems = []
    if not ci_outcome:
        return ["no CI outcome"]
    result = (ci_outcome.get("shards") or {}).get(candidate_id, {}).get("result") or {}
    if result.get("status") != "pass":
        problems.append(f"CI shard status is {result.get('status')!r}, not pass")
    if ci_outcome.get("conclusion") not in ("success", None):
        problems.append(f"CI run conclusion {ci_outcome['conclusion']!r}")
    log = ((ci_outcome.get("shards") or {}).get(candidate_id) or {}).get("log_tail") or ""
    if "OMA guard: ok" not in log:
        problems.append("CI log has no 'OMA guard: ok'")
    if "sorryAx" in log:
        problems.append("CI log mentions sorryAx")
    return problems


def gate_live(target: str, kind: str) -> tuple:
    sys.path.insert(0, str(REPO / "math-firehose"))
    import triage
    solved = set(read_json(SCRATCH / "api-cache" / "solved.json", []) or [])
    if target in solved:
        return False, ["target is in /api/solved"]
    if already_on_main(target, kind):
        return False, [f"submission file for {target} already exists on upstream main"]
    try:
        res = triage.live_target_check(target, cache_dir=str(SCRATCH / "api-cache"),
                                       for_reduction=(kind == "reduction"))
    except Exception as exc:
        return False, [f"live check failed: {exc!r:.300}"]
    reasons = list(res["reasons"])
    if kind == "reduction":
        # Step/reduction nodes are not problems in /api/problems: a 404 there
        # is structural (the target of the open PR #327658 also 404s), so the
        # metadata-missing reason is not a contestation.  The offline indexes
        # (proofs/ and reductions/ on main, checked above) plus the open-PR
        # scan below are the ground truth for these nodes.
        reasons = [r for r in reasons if r != "problem_metadata_missing"]
        if res.get("verdict") not in ("clean", "unknown"):
            return False, reasons or [f"verdict {res.get('verdict')}"]
        return not reasons, reasons or ["clean (no conflicting open PRs)"]
    return res["verdict"] == "clean", reasons or [f"verdict {res['verdict']}"]


def _pr_receipts() -> list:
    text = (SALVO / "OPENED-PRS.md").read_text(encoding="utf-8")
    return re.findall(r"(?m)^\| (\d+) \|", text)


def _halted() -> bool:
    return (SALVO / "AUTOPR-HALT").exists()


def open_pr(candidate: Path, target: str, kind: str, ci_outcome: dict) -> dict:
    if _halted():
        raise SystemExit("auto-PR is halted (AUTOPR-HALT present): diagnose first")
    receipts = _pr_receipts()
    if len(receipts) >= PR_CAP:
        raise SystemExit(f"auto-PR cap reached ({PR_CAP})")
    if receipts:
        last = SALVO / "OPENED-PRS.md"
        age = time.time() - last.stat().st_mtime
        if age < PR_SPACING_S:
            time.sleep(PR_SPACING_S - age)
    text = candidate.read_text(encoding="utf-8")
    data = candidate.read_bytes()
    sha_local = hashlib.sha256(data).hexdigest()
    # Branch on the fork. merge-upstream may be refused (e.g. OAuth app lacks
    # the workflow scope); that is not fatal: fork main is an ancestor of
    # upstream main, so a branch from it still yields a one-file PR diff.
    sync = sh(["gh", "api", "-X", "POST", f"repos/{FORK}/merge-upstream",
               "-f", "branch=main"], check=False)
    sync_ok = sync.returncode == 0
    main_sha = gh_json("api", f"repos/{FORK}/commits/main")["sha"]
    up_sha = gh_json("api", f"repos/{UPSTREAM}/commits/main")["sha"]
    if not sync_ok:
        print(f"open_pr: fork sync unavailable ({sync.stderr.strip()[:200]}); "
              f"branching from fork main {main_sha[:10]} (upstream {up_sha[:10]})")
    slug = re.sub(r"[^A-Za-z0-9._-]+", "-", target).strip("-").lower()
    branch = f"firehose/{slug}"
    existing = sh(["gh", "api", f"repos/{FORK}/git/ref/heads/{branch}"], check=False)
    if existing.returncode == 0:
        branch = f"{branch}-{int(time.time()) % 100000}"
        existing = sh(["gh", "api", f"repos/{FORK}/git/ref/heads/{branch}"], check=False)
    if existing.returncode == 0:
        raise SystemExit(f"branch {branch} already exists on the fork")
    sh(["gh", "api", "-X", "POST", f"repos/{FORK}/git/refs",
        "-f", f"ref=refs/heads/{branch}", "-f", f"sha={main_sha}"])
    upstream_path = (f"proofs/{target}.lean" if kind in ("proof", "disproof")
                     else f"reductions/{target}.lean")
    if not upstream_path:
        raise SystemExit("auto-PR packaging for reductions needs a reductions/ path")
    content_b64 = base64.b64encode(data).decode("ascii")
    put = sh(["gh", "api", "-X", "PUT", f"repos/{FORK}/contents/{upstream_path}",
              "-f", f"message=firehose: {target} ({kind})",
              "-f", f"content={content_b64}", "-f", f"branch={branch}"])
    put_payload = json.loads(put.stdout)
    blob_sha = (put_payload.get("content") or {}).get("sha")
    # Byte-identical verification: read the packaged blob back (base64 -> bytes).
    back = gh_json("api", f"repos/{FORK}/contents/{upstream_path}?ref={branch}")
    raw_bytes = base64.b64decode((back.get("content") or "").replace("\n", ""))
    sha_remote = hashlib.sha256(raw_bytes).hexdigest()
    if sha_remote != sha_local:
        raise SystemExit(f"packaged file differs: local {sha_local[:12]} remote {sha_remote[:12]}")
    body = ("Lease: none\nAgent: opencode\nModel: subq-savant-1.4-free")
    title = target
    pr = sh(["gh", "pr", "create", "--repo", UPSTREAM, "--head", f"dp1x:{branch}",
             "--base", "main", "--title", title, "--body", body])
    url = pr.stdout.strip().splitlines()[-1]
    receipt = {"target": target, "kind": kind, "branch": branch,
               "commit": put_payload.get("commit", {}).get("sha"),
               "blob_sha": blob_sha, "file_sha256": sha_local,
               "ci_run_url": ci_outcome.get("run_url"), "pr_url": url,
               "opened_at": now_iso(), "fork_main": main_sha,
               "upstream_main": up_sha, "fork_synced": sync_ok}
    with (SALVO / "OPENED-PRS.md").open("a", encoding="utf-8") as handle:
        handle.write(f"| {url.rsplit('/', 1)[-1]} | {target} | {kind} | {branch} | "
                     f"{(receipt['commit'] or '')[:10]} | {ci_outcome.get('run_url') or ''} | "
                     f"{sha_local[:16]} | OPEN |\n")
    write_json(SALVO / "pr-receipts" / f"{target}.json", receipt)
    return receipt


def cmd_gate(args) -> int:
    candidate = Path(args.candidate)
    text = candidate.read_text(encoding="utf-8")
    meta = read_json(candidate.with_name(candidate.name + ".meta.json"), {}) or {}
    target = args.target or meta.get("problem") or ""
    kind = meta.get("kind") or "proof"
    target_expr = str(meta.get("target") or "")
    match = TYPE_OF_RE.search(target_expr)
    target_decl = match.group(1) if match else ""
    if not target_decl:
        # Reductions record the target declaration directly (no type_of%).
        target_decl = target_expr.strip() or f"OMA.S_{target.replace('-', '_')}.main"
    ci_outcome = read_json(args.ci_outcome, {}) if args.ci_outcome else {}
    candidate_id = candidate.stem
    report = {"target": target, "kind": kind, "target_decl": target_decl,
              "checked_at": now_iso()}
    report["gate2_lint"] = lint_candidate(candidate)
    report["gate3_semantics"] = gate_semantics(text, target_decl, kind)
    report["gate4_ci"] = gate_ci(ci_outcome, candidate_id)
    live_ok, live_reasons = gate_live(target, kind)
    report["gate1_live"] = [] if live_ok else live_reasons
    all_ok = not any(report[k] for k in
                     ("gate1_live", "gate2_lint", "gate3_semantics", "gate4_ci"))
    report["all_gates_pass"] = all_ok
    print(json.dumps(report, indent=1, ensure_ascii=False))
    write_json(SALVO / "gate-reports" / f"{target}-{kind}.json", report)
    if not all_ok or not args.open_pr:
        return 0 if all_ok else 1
    receipt = open_pr(candidate, target, kind, ci_outcome)
    print(json.dumps(receipt, indent=1))
    return 0


# --------------------------------------------------------------------------
# checkpoint
# --------------------------------------------------------------------------

def cmd_checkpoint(args) -> int:
    branch = sh(["git", "rev-parse", "--abbrev-ref", "HEAD"], cwd=REPO).stdout.strip()
    if branch != BRANCH:
        raise SystemExit(f"refusing to checkpoint on branch {branch!r} (want {BRANCH})")
    progress = SALVO / "PROGRESS.md"
    if args.row:
        with progress.open("a", encoding="utf-8") as handle:
            handle.write("\n" + args.row.rstrip() + "\n")
    pids = ledger_load()
    write_json(SALVO / "pids-snapshot.json", pids)
    paths = [str(Path(p)) for p in args.paths]
    paths += [str(progress.relative_to(REPO)), "math-firehose/ledgers/overnight-tried.jsonl"]
    for path in paths:
        if (REPO / path).exists():
            sh(["git", "add", "--", path], cwd=REPO)
    status = sh(["git", "status", "--porcelain"], cwd=REPO).stdout
    staged = [l for l in status.splitlines() if l[:2].strip()]
    if not staged:
        print("checkpoint: nothing to commit")
        return 0
    sh(["git", "commit", "-m", args.message], cwd=REPO)
    sh(["git", "push", "origin", BRANCH], cwd=REPO)
    print(f"checkpoint: committed and pushed {len(staged)} path(s)")
    return 0


# --------------------------------------------------------------------------
# CLI
# --------------------------------------------------------------------------

def cmd_health(args) -> int:
    print(json.dumps(health_report(), indent=1))
    return 0


WAVE_LOCK = SCRATCH / "WAVE.lock"


def cmd_wave_lock(args) -> int:
    """One wave at a time; a lock older than --stale minutes is stolen."""
    now = time.time()
    if WAVE_LOCK.exists():
        try:
            age_min = (now - WAVE_LOCK.stat().st_mtime) / 60
        except OSError:
            age_min = 0
        if age_min < args.stale:
            print(json.dumps({"acquired": False, "age_min": round(age_min, 1),
                              "holder": WAVE_LOCK.read_text(encoding="utf-8",
                                                           errors="replace")[:300]}))
            return 1
    WAVE_LOCK.parent.mkdir(parents=True, exist_ok=True)
    WAVE_LOCK.write_text(json.dumps({"pid": os.getpid(), "ts": now_iso(),
                                    "wave": args.wave}), encoding="utf-8")
    print(json.dumps({"acquired": True, "wave": args.wave}))
    return 0


def cmd_wave_unlock(args) -> int:
    try:
        WAVE_LOCK.unlink()
        return 0
    except OSError:
        return 1


def cmd_init(args) -> int:
    for d in (SCRATCH, SALVO):
        d.mkdir(parents=True, exist_ok=True)
    if not PIDS.exists():
        write_json(PIDS, [])
    print(json.dumps({"scratch": str(SCRATCH), "salvo": str(SALVO),
                      "pids": str(PIDS), "health": health_report()}, indent=1))
    return 0


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = parser.add_subparsers(dest="command", required=True)

    sub.add_parser("init").set_defaults(func=cmd_init)
    sub.add_parser("health").set_defaults(func=cmd_health)

    pids = sub.add_parser("pids")
    pids_sub = pids.add_subparsers(dest="pids_command", required=True)
    p_add = pids_sub.add_parser("add")
    p_add.add_argument("--pid", type=int, required=True)
    p_add.add_argument("--cmd", required=True)
    p_add.add_argument("--wave", type=int, default=None)
    p_add.set_defaults(func=lambda a: (print(json.dumps(
        pids_add(a.pid, a.cmd, a.wave), indent=1)), 0)[1])
    p_list = pids_sub.add_parser("list")
    p_list.set_defaults(func=lambda a: (print(json.dumps(
        ledger_load(), indent=1)), 0)[1])
    p_reap = pids_sub.add_parser("reap")
    p_reap.add_argument("--wave", type=int, default=None)
    p_reap.set_defaults(func=lambda a: (print(json.dumps(
        pids_reap(a.wave), indent=1)), 0)[1])

    p_wl = sub.add_parser("wave-lock")
    p_wl.add_argument("--wave", type=int, required=True)
    p_wl.add_argument("--stale", type=int, default=75,
                      help="minutes after which an abandoned lock may be stolen")
    p_wl.set_defaults(func=cmd_wave_lock)

    p_wu = sub.add_parser("wave-unlock")
    p_wu.set_defaults(func=cmd_wave_unlock)

    p_lock = sub.add_parser("lock")
    p_lock.add_argument("--n", type=int, default=12)
    p_lock.add_argument("--wave", type=int, required=True)
    p_lock.set_defaults(func=cmd_lock)

    p_gate = sub.add_parser("gate")
    p_gate.add_argument("--candidate", required=True)
    p_gate.add_argument("--target", default=None)
    p_gate.add_argument("--ci-outcome", default=None)
    p_gate.add_argument("--open-pr", action="store_true")
    p_gate.set_defaults(func=cmd_gate)

    p_cp = sub.add_parser("checkpoint")
    p_cp.add_argument("--wave", type=int, required=True)
    p_cp.add_argument("--message", required=True)
    p_cp.add_argument("--row", default=None)
    p_cp.add_argument("--paths", nargs="*", default=[])
    p_cp.set_defaults(func=cmd_checkpoint)

    args = parser.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    raise SystemExit(main())
