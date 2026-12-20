"""Write ``<file>.lean.meta.json`` sidecars for exact-format reduction files.

``verify_candidate.infer_meta`` infers the namespace, ``main`` and the Hk list
from a reduction, but it cannot infer the *target* (the statement after the
last arrow), so every reduction needs a sidecar.  This script derives it from
the file itself:

    python math-firehose/salvo/phase12/make_sidecars.py FILE.lean [...]

Writes ``FILE.lean.meta.json`` next to each input (refuses to overwrite an
existing sidecar unless ``--force``).
"""

from __future__ import annotations

import argparse
import json
import re
from pathlib import Path


def parse_reduction(text: str) -> dict:
    namespace = re.search(r"(?m)^\s*namespace\s+(OMA\.R_[A-Za-z0-9_'.]+)", text)
    if not namespace:
        raise ValueError("no OMA.R_ namespace")
    ns = namespace.group(1)
    hypotheses = re.findall(r"(?m)^\s*def\s+(H\d+)\s*:\s*Prop\b", text)
    main = re.search(r"(?m)^\s*theorem\s+main\s*:\s*(.+?)\s*:=\s*by", text,
                     re.S)
    if not main:
        raise ValueError("no 'theorem main : ... := by'")
    signature = " ".join(main.group(1).split())
    # The target is what follows the last top-level arrow.
    target = signature.rsplit("→", 1)[-1].strip()
    if not target:
        raise ValueError("empty target after the last arrow")
    return {
        "problem": "",
        "kind": "reduction",
        "theorem": f"{ns}.main",
        "target": target,
        "hypotheses": [f"{ns}.{name}" for name in hypotheses],
    }


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("files", nargs="+")
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args(argv)
    failed = 0
    for raw in args.files:
        path = Path(raw)
        sidecar = path.with_name(path.name + ".meta.json")
        if sidecar.exists() and not args.force:
            print(f"skip {sidecar} (exists; --force to overwrite)")
            continue
        try:
            meta = parse_reduction(path.read_text(encoding="utf-8"))
        except (OSError, ValueError) as exc:
            print(f"FAIL {path}: {exc}")
            failed += 1
            continue
        meta["problem"] = path.stem
        sidecar.write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
        print(f"wrote {sidecar}")
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
