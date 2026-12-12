"""Print a Lean script that audits the axioms of every theorem/lemma in EkCheck.lean.

The CI axiom gate used to print a hand-maintained sample of theorems, so an
axiom injected into an ungated theorem could pass. This script derives the list
from the source, in file order, so the transcript covers the whole module and
extends automatically when a theorem is added.

Declarations are recognized by shape, not by keyword alone: after the name the
line must continue with a binder or the type colon. This skips prose such as
"theorem is satisfiable by ..." inside comments.

Usage: python print_axioms.py [path-to-EkCheck.lean] > /tmp/ax.lean
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

NAMESPACE = "Fips203.EkCheck"
DECL = re.compile(r"^\s*(?:theorem|lemma)\s+([A-Za-z0-9_']+)\s*(.*)$")
BINDER_START = (":", "(", "[", "{")


def main() -> int:
    source = Path(sys.argv[1] if len(sys.argv) > 1 else "Formal/EkCheck.lean")
    lines = source.read_text(encoding="utf-8").splitlines()
    names: list[str] = []
    seen: set[str] = set()
    for number, line in enumerate(lines):
        match = DECL.match(line)
        if not match:
            continue
        name, rest = match.group(1), match.group(2).strip()
        if rest and not rest.startswith(BINDER_START):
            continue
        if not rest:
            following = next((l.strip() for l in lines[number + 1:] if l.strip()), "")
            if not following.startswith(BINDER_START):
                continue
        if name not in seen:
            seen.add(name)
            names.append(name)
    if not names:
        print(f"error: no theorem/lemma found in {source}", file=sys.stderr)
        return 1
    out = ["import Formal.EkCheck"]
    out += [f"#print axioms {NAMESPACE}.{name}" for name in names]
    print("\n".join(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
