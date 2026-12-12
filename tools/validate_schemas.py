#!/usr/bin/env python3
"""Validate artifact YAML against the JSON Schemas in localdocs/schemas.

Read-only. Default mode applies the explicit per-error exceptions in
``localdocs/schema-compat.yaml``; ``--strict`` ignores them and fails on every
schema error. Exit codes: 0 clean, 1 validation failure, 2 no schemas found.
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

SCRIPT_ROOT = Path(__file__).resolve().parents[1]
# Run from an installed package or a bare checkout.
sys.path.insert(0, str(SCRIPT_ROOT / "src"))

from frontier.schema_validation import (  # noqa: E402
    COMPAT_PATH,
    SCHEMA_DIR,
    validate_artifact_schemas,
)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--repo",
        type=Path,
        default=SCRIPT_ROOT,
        help="repository root (default: the checkout containing this tool)",
    )
    parser.add_argument(
        "--strict",
        action="store_true",
        help="fail on every schema error; ignore the legacy compatibility allowlist",
    )
    args = parser.parse_args(argv)

    result = validate_artifact_schemas(args.repo, strict=args.strict)
    print(f"checked {result.checked_artifacts} artifact(s) against schemas in {SCHEMA_DIR}")
    if not args.strict:
        print(
            f"legacy exceptions applied: {len(result.suppressed_artifacts)} artifact(s), "
            f"{result.suppressed_errors} schema error(s) suppressed by {COMPAT_PATH}"
        )
    if result.checked_artifacts == 0:
        print(
            f"error: no JSON Schemas found under {args.repo / SCHEMA_DIR}; "
            "refusing to report a green schema gate with no contracts",
            file=sys.stderr,
        )
        return 2
    if result.errors:
        print(f"{len(result.errors)} schema error(s):", file=sys.stderr)
        for error in result.errors:
            print(f"error: {error}", file=sys.stderr)
        return 1
    mode = "strict" if args.strict else "default compatibility"
    print(f"ok: JSON Schema validation clean ({mode} mode)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
