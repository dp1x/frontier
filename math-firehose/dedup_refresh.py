"""Refresh the Step 0 dedup cache and write the upstream-status audit.

Populates ``$FIREHOSE_SCRATCH/api-cache`` (consumed by
``triage.load_dedup_index``) from the allowed endpoints only:

``solved.json``
    ``GET https://lefttosolve.com/api/solved`` (large: cached until
    ``--max-age`` hours old unless ``--force``).
``oma-open-prs.json``
    ``gh pr list --repo lefttosolve2/open-math-agents --state open`` (capped
    at 1,000 by gh) plus ``oma-open-prs-meta.json`` recording the true
    ``search/issues`` total and whether the snapshot is truncated.
``live/``
    Per-target live checks (Phase 12, ``--live``): ``search/issues`` for the
    target and every ``R``/``H`` ancestor, the changed files of each matched
    PR, ``/api/problems/<id>`` and the wiki reduction inventory.  This is the
    authoritative source; the bulk snapshot is only a warm cache.
``fc-main-paths.json`` + ``fc-main/<path>``
    ``gh api repos/google-deepmind/formal-conjectures/git/trees/main`` and
    raw.githubusercontent.com files, fetched only for the target ids given.
``hf-ids.json``
    Only when a local text list of HuggingFace ids is supplied
    (``--hf-ids``): the datasets are parquet and are not decoded here.

It then writes a status audit (default
``math-firehose/queues/dedup_status.json``) with every upstream match per
target, so e.g. an id that is both in ``/api/solved`` and fully proved in
``formal-conjectures`` main is marked ``already_solved_upstream``.

Usage:
    python math-firehose/dedup_refresh.py \
        --ids-from math-firehose/queues/known.json \
        --ids-from math-firehose/queues/steps.json \
        --status-out math-firehose/queues/dedup_status.json
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import time
import urllib.error
import urllib.request
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import triage  # noqa: E402

__all__ = ["load_ids", "refresh", "main"]

SOLVED_URL = "https://lefttosolve.com/api/solved"
OMA_REPO = "lefttosolve2/open-math-agents"
FC_REPO = "google-deepmind/formal-conjectures"
RAW_FC = f"https://raw.githubusercontent.com/{FC_REPO}/main/"
USER_AGENT = "math-firehose-dedup/1.0"


def cache_root(cache_dir=None) -> Path:
    base = Path(cache_dir) if cache_dir is not None else (
        Path(os.environ.get("FIREHOSE_SCRATCH") or r"R:\firehose"))
    return base if base.name.lower() == "api-cache" else base / "api-cache"


def load_ids(paths) -> list[str]:
    """Ids from queue JSON files (list of entries with ``id``, or a list)."""
    ids: list[str] = []
    for raw in paths:
        path = Path(raw)
        data = json.loads(path.read_text(encoding="utf-8"))
        entries = data if isinstance(data, list) else (
            data.get("targets") or data.get("entries")
            or data.get("items") or data.get("problems") or [])
        for entry in entries:
            if isinstance(entry, str):
                value = entry
            elif isinstance(entry, dict):
                value = entry.get("id") or entry.get("problem_id")
            else:
                continue
            if value and str(value) not in ids:
                ids.append(str(value))
    return ids


def _http_get(url: str, dest: Path, max_age_h: float = 0.0,
              force: bool = False, timeout: int = 120) -> Path:
    """Download ``url`` to ``dest`` unless fresh; returns ``dest``."""
    if (not force and dest.is_file() and dest.stat().st_size > 0
            and max_age_h > 0
            and time.time() - dest.stat().st_mtime < max_age_h * 3600):
        return dest
    request = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(request, timeout=timeout) as response:
        body = response.read()
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(body)
    return dest


def _gh_json(args: list[str]):
    proc = subprocess.run(["gh", *args], text=True, capture_output=True)
    if proc.returncode != 0:
        raise RuntimeError(f"gh {' '.join(args)} failed: {proc.stderr.strip()}")
    return json.loads(proc.stdout or "null")


def refresh(ids, cache_dir=None, max_age_h: float = 24.0, force: bool = False,
            hf_ids_file=None, threads: int = 8, live: bool = False,
            log=None) -> dict:
    """Fetch the upstream sources and return the per-target status audit."""
    log = log or (lambda message: print(message, file=sys.stderr))
    root = cache_root(cache_dir)

    # 1. /api/solved (big; human-readable JSON is not guaranteed, so parse
    # only through triage.load_solved_payload).
    try:
        _http_get(SOLVED_URL, root / "solved.json", max_age_h, force)
        log(f"solved: {root / 'solved.json'}")
    except (urllib.error.URLError, OSError, TimeoutError) as exc:
        log(f"solved: unavailable ({exc}); keeping the cached copy")

    # 2. open PRs (bulk snapshot; gh caps at 1000, record the truncation)
    try:
        search = _gh_json(["api", "search/issues?q="
                           f"repo:{OMA_REPO}+is:pr+is:open&per_page=1"])
        total_open = int(search.get("total_count") or 0)
        prs = _gh_json(["pr", "list", "--repo", OMA_REPO, "--state", "open",
                        "--limit", "1000", "--json",
                        "number,title,headRefName"])
        (root / "oma-open-prs.json").write_text(
            json.dumps(prs, indent=1), encoding="utf-8")
        meta = {"total_count": total_open, "fetched": len(prs),
                "truncated": total_open > len(prs)}
        (root / "oma-open-prs-meta.json").write_text(
            json.dumps(meta, indent=1), encoding="utf-8")
        log(f"open PRs: {len(prs)} fetched of {total_open}"
            + (" (TRUNCATED; live per-target checks are authoritative)"
               if meta["truncated"] else ""))
    except RuntimeError as exc:
        log(f"open PRs: unavailable ({exc}); keeping the cached copy")

    # 3. formal-conjectures main tree + the files for these ids
    paths: list[str] = []
    try:
        tree = _gh_json(["api", f"repos/{FC_REPO}/git/trees/main?recursive=1"])
        if tree.get("truncated"):
            log("fc tree: WARNING response truncated; some files may be missed")
        paths = [entry["path"] for entry in tree.get("tree") or []
                 if entry.get("type") == "blob"
                 and entry["path"].endswith(".lean")]
        (root / "fc-main-paths.json").write_text(
            json.dumps(paths, indent=0), encoding="utf-8")
        log(f"fc main: {len(paths)} Lean files indexed")
    except RuntimeError as exc:
        log(f"fc tree: unavailable ({exc}); keeping the cached copy")
        cached = root / "fc-main-paths.json"
        if cached.is_file():
            paths = json.loads(cached.read_text(encoding="utf-8"))

    wanted = sorted({path for pid in ids
                     if (path := triage.fc_file_for_id(pid, paths))})
    missing = [rel for rel in wanted
               if not (root / "fc-main" / rel).is_file()]
    fetched = 0

    def _fetch(rel: str) -> bool:
        dest = root / "fc-main" / rel
        try:
            _http_get(RAW_FC + rel, dest, max_age_h, force)
            return True
        except (urllib.error.URLError, OSError, TimeoutError):
            return False

    with ThreadPoolExecutor(max_workers=max(1, int(threads))) as pool:
        futures = {pool.submit(_fetch, rel): rel for rel in missing}
        for future in as_completed(futures):
            if future.result():
                fetched += 1
    log(f"fc main: {fetched} file(s) downloaded, {len(wanted)} needed, "
        f"{len(wanted) - len(missing)} already cached")

    # 4. optional HuggingFace id list (parquet is not decoded locally)
    hf_path = root / "hf-ids.json"
    if hf_ids_file:
        data = json.loads(Path(hf_ids_file).read_text(encoding="utf-8"))
        hf_path.write_text(json.dumps(sorted({str(x) for x in data})),
                           encoding="utf-8")
        log(f"hf ids: {hf_path}")

    # 5. live per-target checks (Phase 12): authoritative, unlike the capped
    # bulk snapshot above.
    live_results = {}
    if live:
        for position, pid in enumerate(ids, 1):
            try:
                result = triage.live_target_check(pid, cache_dir=root,
                                                  refresh=force)
            except triage.LiveCheckError as exc:
                result = {"id": pid, "verdict": "unknown", "clean": False,
                          "reasons": [str(exc)]}
            live_results[pid] = result
            log(f"live {position}/{len(ids)}: {pid} -> "
                f"{result.get('verdict')}")

    # 6. audit
    index = triage.load_dedup_index(root)
    targets = {}
    for pid in ids:
        found = index.matches(pid)
        live = live_results.get(pid) or {}
        live_verdict = live.get("verdict")
        solved_upstream = bool(found["api_solved"]
                               or found["formal_conjectures_main"] == "proved")
        states = []
        if solved_upstream or live_verdict == "solved_upstream":
            states.append("already_solved_upstream")
        if found["open_pr"] is not None or live_verdict == "contested":
            states.append("open_pr_upstream")
        if live_verdict == "premature":
            states.append("premature_upstream")
        if found["hf_dataset"]:
            states.append("in_hf_dataset")
        if live and live_verdict == "unknown":
            states.append("live_unknown")
        state = states[0] if states else "unformalized"
        targets[pid] = {
            "upstream_state": state,
            "upstream_states": states,
            "api_solved": found["api_solved"],
            "open_pr": ((found["open_pr"] or {}).get("number")
                        if found["open_pr"] else None),
            "formal_conjectures_main": found["formal_conjectures_main"],
            "formal_conjectures_path": found["formal_conjectures_path"],
            "hf_dataset": found["hf_dataset"],
            "live": ({key: live.get(key) for key in (
                "verdict", "clean", "reasons", "parent", "proof_prs",
                "reduction_prs", "existing_reductions")} if live else None),
        }
    return {
        "generated_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "cache_dir": str(root),
        "counts": {
            "targets": len(targets),
            "live_checked": sum(1 for t in targets.values()
                                if t.get("live")),
            "already_solved_upstream": sum(
                1 for t in targets.values()
                if t["upstream_state"] == "already_solved_upstream"),
            "open_pr_upstream": sum(
                1 for t in targets.values()
                if t["upstream_state"] == "open_pr_upstream"),
            "premature_upstream": sum(
                1 for t in targets.values()
                if t["upstream_state"] == "premature_upstream"),
            "live_unknown": sum(
                1 for t in targets.values()
                if t["upstream_state"] == "live_unknown"),
            "unformalized": sum(1 for t in targets.values()
                                if t["upstream_state"] == "unformalized"),
        },
        "targets": targets,
    }


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(
        description="Refresh the Step 0 dedup cache and status audit.")
    parser.add_argument("--ids-from", action="append", default=[],
                        metavar="QUEUE.json",
                        help="queue file with target ids (repeatable)")
    parser.add_argument("--id", action="append", default=[],
                        help="explicit target id (repeatable)")
    parser.add_argument("--cache-dir", default=None)
    parser.add_argument("--max-age", type=float, default=24.0,
                        help="cache freshness in hours (default 24)")
    parser.add_argument("--force", action="store_true")
    parser.add_argument("--hf-ids", default=None,
                        help="JSON/text list of HuggingFace ids")
    parser.add_argument("--threads", type=int, default=8,
                        help="parallel fc-main file downloads (default 8)")
    parser.add_argument("--live", dest="live", action="store_true",
                        default=True,
                        help="run the mandatory live per-target checks "
                             "(default; the capped bulk snapshot is not "
                             "authoritative)")
    parser.add_argument("--no-live", dest="live", action="store_false",
                        help="skip the live per-target checks (offline)")
    parser.add_argument("--status-out",
                        default="math-firehose/queues/dedup_status.json")
    args = parser.parse_args(argv)
    ids = list(args.id)
    for value in load_ids(args.ids_from):
        if value not in ids:
            ids.append(value)
    if not ids:
        print("dedup_refresh: no ids (use --ids-from or --id)", file=sys.stderr)
        return 2
    try:
        audit = refresh(ids, cache_dir=args.cache_dir, max_age_h=args.max_age,
                        force=args.force, hf_ids_file=args.hf_ids,
                        threads=args.threads, live=args.live)
    except RuntimeError as exc:
        print(f"dedup_refresh: {exc}", file=sys.stderr)
        return 1
    if args.status_out:
        out = Path(args.status_out)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(json.dumps(audit, indent=2, ensure_ascii=False) + "\n",
                       encoding="utf-8")
        print(f"wrote {out}", file=sys.stderr)
    print(json.dumps(audit["counts"], ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
