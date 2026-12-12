"""Generate additional signed CBOR edge cases for the third-implementation cell.

These are not part of the committed 32-fixture corpus. They reuse the same
raw-CBOR encoder and fixed Ed25519 key so every message has a real signature;
the point is to isolate the duplicate axis from value encodings, label types,
nesting, and malformed values.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
import sys
sys.path.insert(0, str(HERE.parent))

import gen_fixtures as base  # noqa: E402
import raw_cbor as cbor  # noqa: E402


def edge_table() -> list[dict]:
    i1, i4, i5, i100 = (cbor.int_(n) for n in (1, 4, 5, 100))
    a_eddsa = cbor.int_(base.ALG_EDDSA)
    kid1, kid2 = cbor.bstr(b"\x01"), cbor.bstr(b"\x02")
    talg = cbor.tstr("alg")
    nested_dup = cbor.map_pairs([(i4, kid1), (i4, kid2)])
    nested_unique = cbor.map_pairs([(i4, kid1), (i5, kid2)])
    nonminimal_neg8 = bytes.fromhex("3807")  # major 1, argument 7 -> -8

    return [
        dict(fixture_id="E1", group="edge_duplicate",
             description="protected label 1 repeated three times, same value",
             protected=base._prot(pairs=[(i1, a_eddsa)] * 3),
             unprotected=base._prot(pairs=[]), payload=b"e1-triple-duplicate-alg"),
        dict(fixture_id="E2", group="edge_duplicate",
             description="protected tstr label 'alg' repeated twice",
             protected=base._prot(pairs=[(talg, a_eddsa), (talg, a_eddsa)]),
             unprotected=base._prot(pairs=[]), payload=b"e2-duplicate-tstr-alg"),
        dict(fixture_id="E3", group="edge_duplicate",
             description="protected label 1 repeated with non-minimal value encoding",
             protected=base._prot(pairs=[(i1, nonminimal_neg8), (i1, a_eddsa)]),
             unprotected=base._prot(pairs=[]), payload=b"e3-duplicate-value-encoding"),
        dict(fixture_id="E4", group="edge_duplicate",
             description="unprotected tstr label 'alg' repeated twice; unique protected alg",
             protected=base._prot(pairs=[(i1, a_eddsa)]),
             unprotected=base._prot(pairs=[(talg, a_eddsa), (talg, a_eddsa)]),
             payload=b"e4-unprotected-duplicate-tstr"),
        dict(fixture_id="E5", group="edge_nested",
             description="unique top-level header labels; nested unregistered value has duplicate keys",
             protected=base._prot(pairs=[(i1, a_eddsa), (i100, nested_dup)]),
             unprotected=base._prot(pairs=[]), payload=b"e5-nested-duplicate-value"),
        dict(fixture_id="E6", group="edge_nested_control",
             description="unique top-level header labels; nested unregistered value has unique keys",
             protected=base._prot(pairs=[(i1, a_eddsa), (i100, nested_unique)]),
             unprotected=base._prot(pairs=[]), payload=b"e6-nested-unique-value"),
        dict(fixture_id="E7", group="edge_malformed_duplicate",
             description="protected label 1 repeated twice, both values unregistered",
             protected=base._prot(pairs=[(i1, cbor.int_(9999)), (i1, cbor.int_(9999))]),
             unprotected=base._prot(pairs=[]), payload=b"e7-duplicate-both-invalid"),
    ]


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", default=str(HERE / "vectors" / "edge_cases.jsonl"))
    args = parser.parse_args()
    signer = base.Ed25519PrivateKey.from_private_bytes(base.ED25519_SEED)
    fixtures = [base.build(spec, signer) for spec in edge_table()]
    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    with out.open("w", encoding="utf-8") as handle:
        for fixture in fixtures:
            handle.write(json.dumps(fixture, sort_keys=True) + "\n")
            print(f"{fixture['fixture_id']} {fixture['group']} {fixture['protected_raw_hex']}")
    print(f"wrote {len(fixtures)} edge cases to {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
