"""Check a generated Lean axiom transcript against Frontier's trust policy.

Rejects:
- any forbidden axiom (sorryAx, Lean.ofReduceBool, Lean.trustCompiler);
- any axiom outside the allowed set {propext, Classical.choice, Quot.sound};
- malformed output lines.

Usage: python check_axioms.py <transcript.txt>
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}
LINE = re.compile(r"^'(.*?)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)$")


def main() -> int:
    if len(sys.argv) != 2:
        print("usage: check_axioms.py <transcript.txt>", file=sys.stderr)
        return 2
    path = Path(sys.argv[1])
    text = path.read_text(encoding="utf-8", errors="replace")
    checked = 0
    problems: list[str] = []
    for raw in text.splitlines():
        line = raw.strip()
        if not line:
            continue
        match = LINE.match(line)
        if not match:
            problems.append(f"unparseable line: {line}")
            continue
        name, axioms = match.group(1), match.group(2)
        checked += 1
        names = {a.strip() for a in axioms.split(",")} if axioms else set()
        bad = names & FORBIDDEN
        if bad:
            problems.append(f"{name}: forbidden axiom(s) {sorted(bad)}")
        outside = names - ALLOWED
        if outside:
            problems.append(f"{name}: axiom(s) outside the allowed set: {sorted(outside)}")
    if checked == 0:
        problems.append("no axiom lines found")
    if problems:
        for problem in problems:
            print(f"FAIL: {problem}", file=sys.stderr)
        return 1
    print(f"ok: {checked} declaration(s) checked; axioms within {sorted(ALLOWED)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
