#!/usr/bin/env python3
"""Lint every artifact YAML for parse errors and duplicate keys, with a location.

`frontier validate` reports a malformed artifact as a dangling reference,
which points at the wrong thing: the ID never becomes visible, so every
artifact linking it is reported as broken. Parsing first gives the real error
and the real line.

A repeated mapping key is reported too. `yaml.safe_load` keeps only the last
value, so a duplicate silently discards one of two claims -- `msn-2026-0023`
recorded a real `terminal_reason` and then a second `terminal_reason: null`.
Keys are compared by their resolved value, so `yes`/`true` are a duplicate and
`1`/`!!str 1` are not.

Historical duplicates that predate this check are pinned in
`tools/known_duplicate_keys.yaml` with the expected occurrence count at each
path and reported as deferred. A duplicate at an unpinned path, or more
occurrences than a pinned count allows, fails. A missing, unreadable or
malformed baseline is an error (exit 2), never a silently disabled gate.
`--strict` ignores the baseline and fails on every duplicate.

Writes nothing and changes nothing. Exit codes: 0 no new problems, 1 at least
one artifact does not parse, repeats an unpinned key or exceeds a pinned
count, or lacks an envelope field, 2 the baseline itself could not be used.
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

import yaml

SCRIPT_ROOT = Path(__file__).resolve().parents[1]
# The tool must run both from an installed package (CI) and from a bare
# checkout, so resolve `frontier` relative to this file rather than the CWD.
sys.path.insert(0, str(SCRIPT_ROOT / "src"))

from frontier.lint import (  # noqa: E402
    BaselineEntry,
    BaselineError,
    find_duplicate_keys,
    load_duplicate_baseline,
)

DIRS = ["knowledge", "missions", "formal"]
REQUIRED_FIELDS = (
    "id",
    "type",
    "status",
    "created_at",
    "updated_at",
    "summary",
    "epistemic_status",
    "provenance",
    "links",
)
DEFAULT_BASELINE = SCRIPT_ROOT / "tools" / "known_duplicate_keys.yaml"


def lint(
    root: Path,
    *,
    baseline: dict[BaselineEntry, int] | None = None,
    strict: bool = False,
) -> tuple[int, list[tuple[Path, str]], list[tuple[Path, str]]]:
    """Return ``(files_scanned, failures, deferred_duplicates)`` for ``root``.

    A duplicate whose ``(file, path, key)`` is pinned is deferred up to the
    pinned ``count``; any further occurrence at the same path fails, as does a
    duplicate at an unpinned path. ``strict`` defers nothing.
    """
    pinned = baseline if baseline is not None else {}
    failures: list[tuple[Path, str]] = []
    deferred: list[tuple[Path, str]] = []
    count = 0
    for d in DIRS:
        base = root / d
        if not base.is_dir():
            continue
        for path in sorted(base.rglob("*.yaml")):
            rel = path.relative_to(root)
            if rel.parts and rel.parts[0] == "knowledge" and rel.parts[1:2] in (
                ("indices",),
                ("notes",),
            ):
                continue
            count += 1
            text = path.read_text(encoding="utf-8")
            seen_here: dict[BaselineEntry, int] = {}
            for duplicate in find_duplicate_keys(text):
                entry = (rel.as_posix(), duplicate.path, duplicate.key)
                if strict:
                    failures.append((rel, duplicate.message()))
                    continue
                seen_here[entry] = seen_here.get(entry, 0) + 1
                allowed = pinned.get(entry, 0)
                if seen_here[entry] <= allowed:
                    deferred.append((rel, duplicate.message()))
                elif allowed:
                    failures.append(
                        (
                            rel,
                            f"{duplicate.message()}; {seen_here[entry]} occurrence(s) "
                            f"at this path exceed the pinned count of {allowed}",
                        )
                    )
                else:
                    failures.append((rel, duplicate.message()))
            try:
                doc = yaml.safe_load(text)
            except Exception as exc:
                failures.append((rel, str(exc).replace("\n", " ")))
                continue
            if not isinstance(doc, dict):
                failures.append(
                    (rel, f"top level is {type(doc).__name__}, not a mapping")
                )
                continue
            for key in REQUIRED_FIELDS:
                if key not in doc:
                    failures.append((rel, f"missing required field {key!r}"))
    return count, failures, deferred


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--root",
        type=Path,
        default=SCRIPT_ROOT,
        help="repository root to lint (default: the checkout containing this tool)",
    )
    parser.add_argument(
        "--baseline",
        type=Path,
        default=DEFAULT_BASELINE,
        help="known duplicate-key baseline (default: tools/known_duplicate_keys.yaml)",
    )
    parser.add_argument(
        "--strict",
        action="store_true",
        help="fail on every duplicate key, including baseline entries",
    )
    args = parser.parse_args(argv)

    baseline: dict[BaselineEntry, int] = {}
    if not args.strict:
        try:
            baseline = load_duplicate_baseline(args.baseline)
        except BaselineError as exc:
            print(f"error: {exc}", file=sys.stderr)
            print(
                "refusing to lint with an unusable duplicate-key baseline; "
                "fix it or use --strict to fail on every duplicate",
                file=sys.stderr,
            )
            return 2

    count, failures, deferred = lint(args.root, baseline=baseline, strict=args.strict)
    print(f"scanned {count} artifact file(s) under {', '.join(DIRS)}")
    for rel, msg in deferred:
        print(f"  known duplicate deferred: {rel}\n      {msg}")
    if deferred:
        print(f"{len(deferred)} known duplicate key(s) deferred by {args.baseline}")
    if failures:
        print(f"\n{len(failures)} problem(s):")
        for rel, msg in failures:
            print(f"  {rel}\n      {msg}")
        return 1
    if args.strict:
        print(
            "all artifacts parse, carry the required envelope fields, "
            "and contain no duplicate scalar mapping keys"
        )
    else:
        print(
            "no duplicate scalar mapping keys outside the baseline; "
            "all artifacts parse and carry the required envelope fields"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
