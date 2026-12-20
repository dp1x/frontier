"""Axiom-report gate for an OMA submission theorem.

Parses the ``#print axioms`` lines of a Lean transcript and rejects
forbidden axioms (``sorryAx``, ``Lean.ofReduceBool``, ``Lean.trustCompiler``)
and anything outside the allowlist ``{propext, Classical.choice, Quot.sound}``.

Python 3.11 standard library only.

Usage:
    python math-firehose/lean/check_axioms.py TRANSCRIPT [THEOREM ...]

With no theorem names every reported declaration is checked. With names, each
named theorem must have exactly one report line (a missing line is a failure:
a transcript that silently omitted the audit must not pass).
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}
# The axiom list may be line-wrapped by Lean's pretty printer (long theorem
# names), so match over the whole text instead of line by line.
LINE = re.compile(
    r"'(?P<name>[^']*)' (?:(?:depends on axioms: "
    r"\[(?P<axioms>[A-Za-z0-9_.,\s]*?)\]|does not depend on any axioms))"
)


def check_transcript(text: str, theorems: list[str] | None = None) -> list[str]:
    """Return human-readable problems with an axiom transcript (empty = ok)."""
    problems: list[str] = []
    for bad in sorted(FORBIDDEN):
        if bad in text:
            problems.append(f"forbidden token {bad} in transcript")
    seen: dict[str, int] = {}
    for match in LINE.finditer(text):
        name, axioms = match.group("name"), match.group("axioms")
        seen[name] = seen.get(name, 0) + 1
        names = {a.strip() for a in axioms.split(",")} if axioms else set()
        bad = names & FORBIDDEN
        if bad:
            problems.append(f"{name}: forbidden axiom(s) {sorted(bad)}")
        outside = names - ALLOWED
        if outside:
            problems.append(
                f"{name}: axiom(s) outside the allowed set: {sorted(outside)}"
            )
    if theorems:
        for theorem in theorems:
            count = seen.get(theorem, 0)
            if count != 1:
                problems.append(
                    f"{theorem}: expected exactly one axiom report line, found {count}"
                )
    elif not seen:
        problems.append("no axiom lines found in transcript")
    return problems


def main(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if not args:
        print(__doc__.split("Usage:")[1].strip(), file=sys.stderr)
        return 2
    path, theorems = args[0], args[1:]
    try:
        text = Path(path).read_text(encoding="utf-8", errors="replace")
    except OSError as exc:
        print(f"check_axioms: {exc}", file=sys.stderr)
        return 2
    problems = check_transcript(text, theorems or None)
    if problems:
        for problem in problems:
            print(f"FAIL: {problem}", file=sys.stderr)
        return 1
    print(f"ok: axioms within {sorted(ALLOWED)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
