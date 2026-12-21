"""Ultra-fresh upstream feed: path+blob-sha diff of statements/ and reductions/.

Keeps a small state file under ``$FIREHOSE_SCRATCH/api-cache/feed/`` (head sha
plus one path->blob-sha map per directory) and diffs the upstream main trees
against it.  Three trees API calls per refresh (root + 2 subtrees), no full
clone, no giant JSON.

Usage:
    python math-firehose/feed_refresh.py [--hours 2] [--json-out PATH]

Prints a compact JSON: head, hours, recent commits (sha/date/message) and the
added/modified/removed statement and reduction paths.  Added entries are also
annotated with whether the matching proofs/<id>.lean already exists in the
offline proofs index (dedup ground truth).
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import time
from datetime import datetime, timedelta, timezone
from pathlib import Path

UPSTREAM = "lefttosolve2/open-math-agents"
DEFAULT_SCRATCH = r"R:\firehose"


def gh_json(*args, attempts: int = 5):
    last = ""
    for attempt in range(attempts):
        proc = subprocess.run(["gh", "api", *args], text=True,
                              capture_output=True)
        if proc.returncode == 0:
            return json.loads(proc.stdout or "null")
        last = (proc.stderr or proc.stdout).strip()
        if attempt == attempts - 1 or not any(
                hint in last.lower() for hint in
                ("429", "rate limit", "secondary rate", "abuse",
                 "too many requests", "heavy server load")):
            break
        time.sleep(min(300, 30 * (2 ** attempt)))
    raise RuntimeError(f"gh api {' '.join(args)} failed: {last[:500]}")


def scratch_root() -> Path:
    import os
    return Path(os.environ.get("FIREHOSE_SCRATCH") or DEFAULT_SCRATCH)


def subtree_entries(root_sha: str, name: str) -> dict:
    root = gh_json(f"repos/{UPSTREAM}/git/trees/{root_sha}")
    sha = next((e["sha"] for e in root["tree"]
                if e["path"] == name and e["type"] == "tree"), None)
    if sha is None:
        return {}
    sub = gh_json(f"repos/{UPSTREAM}/git/trees/{sha}")
    return {e["path"]: e["sha"] for e in sub["tree"] if e["type"] == "blob"}


def diff(old: dict, new: dict) -> dict:
    return {
        "added": sorted(set(new) - set(old)),
        "modified": sorted(p for p in set(new) & set(old) if new[p] != old[p]),
        "removed": sorted(set(old) - set(new)),
    }


def proofs_index_names() -> set:
    path = scratch_root() / "api-cache" / "proofs-index.json"
    try:
        payload = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return set()
    return set(payload.get("proofs") or [])


def main(argv=None) -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--hours", type=float, default=2.0)
    parser.add_argument("--json-out", default=None)
    args = parser.parse_args(argv)

    state_path = scratch_root() / "api-cache" / "feed" / "state.json"
    try:
        state = json.loads(state_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        state = {}

    head = gh_json(f"repos/{UPSTREAM}/commits/main")["sha"]
    result = {"head": head, "previous_head": state.get("head"),
              "hours": args.hours, "checked_at": datetime.now(
                  timezone.utc).isoformat()}
    if state.get("head") == head:
        result["unchanged"] = True
        result["statements"] = {"added": [], "modified": [], "removed": []}
        result["reductions"] = {"added": [], "modified": [], "removed": []}
        result["recent_commits"] = []
    else:
        since = (datetime.now(timezone.utc)
                 - timedelta(hours=args.hours)).strftime("%Y-%m-%dT%H:%M:%SZ")
        commits = gh_json(
            f"repos/{UPSTREAM}/commits?since={since}&per_page=100")
        result["recent_commits"] = [
            {"sha": c["sha"],
             "date": c["commit"]["committer"]["date"],
             "message": c["commit"]["message"].splitlines()[0][:120]}
            for c in commits]
        statements = subtree_entries(head, "statements")
        reductions = subtree_entries(head, "reductions")
        result["statements"] = diff(state.get("statements") or {}, statements)
        result["reductions"] = diff(state.get("reductions") or {}, reductions)
        state_path.parent.mkdir(parents=True, exist_ok=True)
        state_path.write_text(json.dumps({
            "head": head, "fetched_at": time.time(),
            "statements": statements, "reductions": reductions},
            separators=(",", ":")), encoding="utf-8")

    proofs = proofs_index_names()
    for lane in ("statements", "reductions"):
        for entry in result[lane]["added"] + result[lane]["modified"]:
            stem = Path(entry).stem
            result.setdefault("proof_on_main", {})[entry] = (
                f"{stem}.lean" in proofs)
    text = json.dumps(result, indent=1)
    if args.json_out:
        out = Path(args.json_out)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(text + "\n", encoding="utf-8")
    print(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
