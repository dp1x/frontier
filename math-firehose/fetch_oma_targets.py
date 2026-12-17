"""Vendor the OMA statement/reduction files a queued target needs.

Fetches ``statements/<id>.lean`` or ``reductions/<X>.R<n>.lean`` from
HuggingFace (Left-To-Solve/open-problems, Left-To-Solve/lean-proofs) or
GitHub raw, with the rate-limited cache-first layer of oma_fetch.py, into
``math-firehose/lean/oma/<kind>/`` so stage_oma.py can build the matching
OMAStatements / OMAReductions modules in CI.

Usage:
    python math-firehose/fetch_oma_targets.py statements mo-301039
    python math-firehose/fetch_oma_targets.py reductions mo-301039.R1
"""

from __future__ import annotations

import argparse
import shutil
import sys
from pathlib import Path

from oma_fetch import fetch_oma_file

KINDS = ("statements", "reductions")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("kind", choices=KINDS)
    parser.add_argument("names", nargs="+", help="target id(s), e.g. mo-301039.R1")
    parser.add_argument(
        "--lean-dir",
        default=str(Path(__file__).resolve().parent / "lean"),
        help="Lake project directory (default: math-firehose/lean)",
    )
    args = parser.parse_args(argv)
    target_dir = Path(args.lean_dir) / "oma" / args.kind
    target_dir.mkdir(parents=True, exist_ok=True)
    failed = 0
    for name in args.names:
        try:
            cached = fetch_oma_file(args.kind, name)
        except (RuntimeError, ValueError) as exc:
            print(f"FAIL {args.kind}/{name}: {exc}", file=sys.stderr)
            failed += 1
            continue
        dest = target_dir / f"{name}.lean"
        shutil.copyfile(cached, dest)
        print(f"vendored {dest} ({dest.stat().st_size} bytes)")
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
