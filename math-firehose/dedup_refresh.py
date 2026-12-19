"""Refresh the Step 0 dedup cache and write the upstream-status audit.

Populates ``$FIREHOSE_SCRATCH/api-cache`` (consumed by
``triage.load_dedup_index``) from the allowed endpoints only:

``solved.json``
    ``GET https://lefttosolve.com/api/solved`` (large: cached until
    ``--max-age`` hours old unless ``--force``).
``oma-open-prs.json``
    ``gh pr list --repo lefttosolve2/open-math-agents --state open``.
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
            hf_ids_file=None, threads: int = 8, log=None) -> dict:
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

    # 2. open PRs
    try:
        prs = _gh_json(["pr", "list", "--repo", OMA_REPO, "--state", "open",
                        "--limit", "1000", "--json",
                        "number,title,headRefName"])
        (root / "oma-open-prs.json").write_text(
            json.dumps(prs, indent=1), encoding="utf-8")
        log(f"open PRs: {len(prs)}")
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

    # 5. audit
    index = triage.load_dedup_index(root)
    targets = {}
    for pid in ids:
        found = index.matches(pid)
        solved_upstream = bool(found["api_solved"]
                               or found["formal_conjectures_main"] == "proved")
        state = "unformalized"
        if solved_upstream:
            state = "already_solved_upstream"
        elif found["open_pr"] is not None:
            state = "open_pr_upstream"
        elif found["hf_dataset"]:
            state = "in_hf_dataset"
        targets[pid] = {
            "upstream_state": state,
            "api_solved": found["api_solved"],
            "open_pr": ((found["open_pr"] or {}).get("number")
                        if found["open_pr"] else None),
            "formal_conjectures_main": found["formal_conjectures_main"],
            "formal_conjectures_path": found["formal_conjectures_path"],
            "hf_dataset": found["hf_dataset"],
        }
    return {
        "generated_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "cache_dir": str(root),
        "counts": {
            "targets": len(targets),
            "already_solved_upstream": sum(
                1 for t in targets.values()
                if t["upstream_state"] == "already_solved_upstream"),
            "open_pr_upstream": sum(
                1 for t in targets.values()
                if t["upstream_state"] == "open_pr_upstream"),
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
                        threads=args.threads)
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
