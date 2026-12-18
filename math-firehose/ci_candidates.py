"""Candidate discovery for the math-firehose GitHub Actions workflow.

Replaces the inline Python duplicated across jobs in
``.github/workflows/math-firehose.yml``.

Modes
-----
changed
    Submission candidates touched by the event (git diff base..head on a
    push, base...head on a pull request), or the dispatch glob. Only
    ``math-firehose/candidates/{proofs,reductions,batch}/**.lean`` count.
batch
    The parallel-matrix input: up to ``--limit`` (20) files from
    ``math-firehose/candidates/batch/*.lean`` as a JSON list of
    ``{"file", "id"}`` objects, for ``strategy.matrix.candidate``.

Usage
-----
    python math-firehose/ci_candidates.py --mode changed \
        --event push --before SHA --after SHA
    python math-firehose/ci_candidates.py --mode batch \
        --github-output "$GITHUB_OUTPUT"
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path

__all__ = ["ACCEPTED_PREFIXES", "changed_candidates", "batch_candidates", "main"]

ACCEPTED_PREFIXES = (
    "math-firehose/candidates/proofs/",
    "math-firehose/candidates/reductions/",
    "math-firehose/candidates/batch/",
)
BATCH_PREFIX = "math-firehose/candidates/batch/"


def _accepted(path: str) -> bool:
    return path.endswith(".lean") and path.startswith(ACCEPTED_PREFIXES)


def changed_candidates(repo_root=".", event="push", base="", head="",
                       glob_pattern=None) -> list[str]:
    """Submission candidate paths for the current event, sorted."""
    root = Path(repo_root)
    files: list[str] = []

    def add(paths):
        for path in paths:
            path = str(path).strip().replace("\\", "/")
            if _accepted(path) and (root / path).is_file() and path not in files:
                files.append(path)

    def from_glob(pattern):
        pattern = pattern or "math-firehose/candidates/**/*.lean"
        add(str(p.relative_to(root)) if p.is_absolute() else str(p)
            for p in sorted(root.glob(pattern)) if p.is_file())

    if event == "workflow_dispatch":
        from_glob(glob_pattern)
    elif base and head and set(base) != {"0"}:
        separator = "..." if event == "pull_request" else ".."
        proc = subprocess.run(
            ["git", "diff", "--name-only", f"{base}{separator}{head}"],
            cwd=str(root), text=True, capture_output=True)
        if proc.returncode == 0:
            add(proc.stdout.splitlines())
        else:
            print(proc.stderr, file=sys.stderr)
            from_glob(glob_pattern)
    else:
        from_glob(glob_pattern)
    return sorted(files)


def batch_candidates(repo_root=".", limit: int = 20) -> list[dict]:
    """The parallel matrix input: ``[{"file", "id"}]`` for batch files."""
    root = Path(repo_root)
    entries = []
    for path in sorted(root.glob(BATCH_PREFIX + "*.lean")):
        if not path.is_file():
            continue
        entries.append({"file": path.as_posix().replace(str(root.as_posix()) + "/", "", 1),
                        "id": path.stem})
        if len(entries) >= limit:
            break
    return entries


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--mode", choices=["changed", "batch"], required=True)
    parser.add_argument("--repo-root", default=".")
    parser.add_argument("--event", default="push")
    parser.add_argument("--base", default="")
    parser.add_argument("--head", default="")
    parser.add_argument("--glob", dest="glob_pattern", default=None)
    parser.add_argument("--limit", type=int, default=20)
    parser.add_argument("--out", default=None)
    parser.add_argument("--github-output", default=None,
                        help="append batch=.../has_batch=... to this file")
    args = parser.parse_args(argv)
    if args.mode == "changed":
        files = changed_candidates(args.repo_root, event=args.event,
                                   base=args.base, head=args.head,
                                   glob_pattern=args.glob_pattern)
        payload = "\n".join(files) + ("\n" if files else "")
        if args.out:
            Path(args.out).write_text(payload, encoding="utf-8")
        else:
            print(payload, end="")
        return 0
    entries = batch_candidates(args.repo_root, limit=args.limit)
    payload = json.dumps(entries)
    if args.github_output:
        with open(args.github_output, "a", encoding="utf-8") as handle:
            handle.write(f"batch={payload}\n")
            handle.write(f"has_batch={'true' if entries else 'false'}\n")
    if args.out:
        Path(args.out).write_text(payload + "\n", encoding="utf-8")
    else:
        print(payload)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
