"""Run the discriminating ordering corpus against CBOR implementations.

Per-cell status vocabulary (a cell is one implementation x mode x vector):

    MATCH_4_2_1   actual bytes equal the 4.2.1 expected value
    MATCH_4_2_3   actual bytes equal the 4.2.3 expected value
    MATCH_BOTH    control vector where both rules coincide and actual matches
    DIVERGENT     well-formed output that equals neither expected value
    NOT_EXPRESSIBLE  the implementation's public API cannot represent the
                     item (map-as-key, duplicate keys, ...), so nothing was
                     measured for that cell
    ERROR         the encoder raised
    NOT_TESTED    the mode does not exist in that implementation

A cell is never PASS: "PASS" would have to name a rule, and the whole point of
the corpus is that the two rules are different requirements.

Structural verdicts come from ``rfc8949_ordering.inspect`` applied to whatever
bytes the implementation produced.  They are independent of the expected-value
comparison: an implementation can be DIVERGENT on bytes and still satisfy one
rule's ordering (for example when it differs in a value encoding).
"""

from __future__ import annotations

import argparse
import importlib
import json
from pathlib import Path

import ordering_corpus as corpus
import rfc8949_ordering as rfc

HERE = Path(__file__).parent


# ---------------------------------------------------------------------------
# Item conversion for Python-library adapters
# ---------------------------------------------------------------------------

def to_python(item, for_key=False):
    """Convert an item-model value to a Python object for a library adapter.

    Raises ``TypeError`` when the value has no Python equivalent that a
    dict-keyed API can express (a map used as a key, duplicate keys, ...).
    """
    kind = item[0]
    if kind in ("int", "uint", "nint"):
        value = item[1]
        return value if kind == "int" else (value if kind == "uint" else -1 - value)
    if kind == "tstr":
        return item[1]
    if kind == "bstr":
        return bytes(item[1])
    if kind == "bool":
        return bool(item[1])
    if kind == "null":
        return None
    if kind == "float":
        return item[1]
    if kind == "array":
        return tuple(to_python(i, True) for i in item[1])
    if kind == "map":
        pairs = item[1]
        mapping = {}
        for key, value in pairs:
            if key[0] == "map":
                raise TypeError("map used as a map key is not hashable in Python")
            python_key = to_python(key, True)
            if python_key in mapping:
                raise TypeError(f"duplicate or colliding Python key {python_key!r}")
            mapping[python_key] = to_python(value)
        if len(mapping) != len(pairs):
            raise TypeError("Python dict collapsed map entries")
        return mapping
    if kind == "tag":
        return ("__tag__", item[1], to_python(item[2]))
    if kind == "undefined":
        return ("__undefined__",)
    raise TypeError(f"unsupported item kind {kind!r}")


# ---------------------------------------------------------------------------
# Adapters
# ---------------------------------------------------------------------------

class Cbor2Adapter:
    name = "cbor2"

    def __init__(self):
        self.module = importlib.import_module("cbor2")
        self.version = getattr(self.module, "__version__", None) or _dist_version("cbor2")
        self.supports_canonical = True

    def _prepare(self, item):
        value = to_python(item)

        def convert(node):
            if isinstance(node, tuple) and len(node) == 3 and node[0] == "__tag__":
                return self.module.CBORTag(node[1], convert(node[2]))
            if isinstance(node, tuple) and node == ("__undefined__",):
                return self.module.undefined
            if isinstance(node, tuple):
                return tuple(convert(i) for i in node)
            if isinstance(node, list):
                return [convert(i) for i in node]
            if isinstance(node, dict):
                return {convert(k): convert(v) for k, v in node.items()}
            return node

        return convert(value)

    def encode(self, item, mode):
        prepared = self._prepare(item)
        if mode == "canonical":
            return self.module.dumps(prepared, canonical=True)
        if mode == "default":
            return self.module.dumps(prepared)
        raise ValueError(mode)

    def decode(self, data):
        try:
            value = self.module.loads(data)
        except Exception as exc:  # noqa: BLE001 - the exception is the measurement
            return {"accepted": False, "error": f"{type(exc).__name__}: {exc}", "preview": None}
        return {"accepted": True, "error": None, "preview": repr(value)[:400]}


class CborXAdapter:
    """cbor-x through a Node driver; no canonical mode exists."""

    name = "cbor-x"
    supports_canonical = False

    def __init__(self, driver: Path):
        self.driver = driver
        package = driver.parent / "node_modules" / "cbor-x" / "package.json"
        self.version = json.loads(package.read_text(encoding="utf-8"))["version"] if package.exists() else None

    def encode(self, item, mode):
        if mode == "canonical":
            raise NotImplementedError("cbor-x has no canonical mode")
        return bytes.fromhex(self._call({"data": _to_driver(item)}))

    def _call(self, request):
        import subprocess
        payload = json.dumps(request)
        proc = subprocess.run(
            ["node", str(self.driver)],
            input=payload, capture_output=True, text=True, timeout=60,
            cwd=str(self.driver.parent),
        )
        out = proc.stdout.strip()
        if out.startswith("OK:"):
            return out[3:]
        raise RuntimeError((out or proc.stderr.strip())[:400])

    def decode(self, data):
        try:
            preview = self._call({"mode": "decode", "hex": data.hex()})
        except Exception as exc:  # noqa: BLE001
            return {"accepted": False, "error": f"{type(exc).__name__}: {exc}", "preview": None}
        if preview.startswith("ERR:"):
            return {"accepted": False, "error": preview[4:], "preview": None}
        return {"accepted": True, "error": None, "preview": preview[:400]}


class CiboriumAdapter:
    """ciborium through a Rust driver binary; canonical through CanonicalValue."""

    name = "ciborium"
    supports_canonical = True

    def __init__(self, driver: Path, version: str):
        self.driver = driver
        self.version = version

    def encode(self, item, mode):
        import subprocess
        payload = json.dumps({"mode": mode, "data": _to_driver(item)})
        proc = subprocess.run(
            [str(self.driver)],
            input=payload, capture_output=True, text=True, timeout=60,
        )
        out = proc.stdout.strip()
        if out.startswith("OK:"):
            return bytes.fromhex(out[3:])
        raise RuntimeError((out or proc.stderr.strip())[:400])

    def decode(self, data):
        import subprocess
        try:
            proc = subprocess.run(
                [str(self.driver)],
                input=json.dumps({"mode": "decode", "hex": data.hex()}),
                capture_output=True, text=True, timeout=60,
            )
        except Exception as exc:  # noqa: BLE001
            return {"accepted": False, "error": f"{type(exc).__name__}: {exc}", "preview": None}
        out = proc.stdout.strip()
        if out.startswith("OK:"):
            return {"accepted": True, "error": None, "preview": out[3:][:400]}
        return {"accepted": False, "error": out[4:] if out.startswith("ERR:") else out[:400], "preview": None}


def _to_driver(item):
    """Neutral JSON description shared by the JavaScript and Rust drivers."""
    kind = item[0]
    if kind in ("int", "uint", "nint"):
        value = item[1]
        return value if kind != "nint" else -1 - value
    if kind == "tstr":
        return item[1]
    if kind == "bool":
        return bool(item[1])
    if kind == "null":
        return None
    if kind == "float":
        return item[1]
    if kind == "bstr":
        return {"t": "bytes", "hex": bytes(item[1]).hex()}
    if kind == "array":
        return {"t": "array", "items": [_to_driver(i) for i in item[1]]}
    if kind == "map":
        return {"t": "map", "pairs": [[_to_driver(k), _to_driver(v)] for k, v in item[1]]}
    if kind == "tag":
        return {"t": "tag", "tag": item[1], "content": _to_driver(item[2])}
    if kind == "undefined":
        return {"t": "undefined"}
    raise TypeError(f"unsupported item kind {kind!r}")


def _dist_version(name):
    try:
        from importlib.metadata import version
        return version(name)
    except Exception:
        return None


# ---------------------------------------------------------------------------
# Measurement
# ---------------------------------------------------------------------------

def classify(actual: bytes, vector) -> str:
    if actual.hex() == vector["expected_4_2_1"] == vector["expected_4_2_3"]:
        return "MATCH_BOTH"
    if actual.hex() == vector["expected_4_2_1"]:
        return "MATCH_4_2_1"
    if actual.hex() == vector["expected_4_2_3"]:
        return "MATCH_4_2_3"
    return "DIVERGENT"


def measure(adapter, modes=("default", "canonical"), reverse_probe=True):
    cells = []
    probe_rows = []
    for vector in corpus.ordering_vectors():
        for mode in modes:
            if mode == "canonical" and not getattr(adapter, "supports_canonical", False):
                cells.append({
                    "impl": adapter.name, "version": adapter.version, "mode": mode,
                    "vector_id": vector["id"], "category": vector["category"],
                    "status": "NOT_TESTED", "reason": "no canonical mode in this implementation",
                    "actual_hex": None, "structural_ordering": None, "shape_violations": [],
                })
                continue
            try:
                actual = adapter.encode(vector["item"], mode)
            except TypeError as exc:
                cells.append({
                    "impl": adapter.name, "version": adapter.version, "mode": mode,
                    "vector_id": vector["id"], "category": vector["category"],
                    "status": "NOT_EXPRESSIBLE", "reason": str(exc),
                    "actual_hex": None, "structural_ordering": None, "shape_violations": [],
                })
                continue
            except Exception as exc:  # noqa: BLE001 - the exception IS the measurement
                cells.append({
                    "impl": adapter.name, "version": adapter.version, "mode": mode,
                    "vector_id": vector["id"], "category": vector["category"],
                    "status": "ERROR", "reason": f"{type(exc).__name__}: {exc}",
                    "actual_hex": None, "structural_ordering": None, "shape_violations": [],
                })
                continue
            report = rfc.inspect(actual)
            cells.append({
                "impl": adapter.name, "version": adapter.version, "mode": mode,
                "vector_id": vector["id"], "category": vector["category"],
                "status": classify(actual, vector),
                "actual_hex": actual.hex(),
                "expected_4_2_1": vector["expected_4_2_1"],
                "expected_4_2_3": vector["expected_4_2_3"],
                "structural_ordering": report["ordering"],
                "shape_violations": report["shape_violations"],
                "reason": None,
            })
            if reverse_probe:
                try:
                    reversed_item = ("map", list(reversed(vector["item"][1])))
                    reversed_bytes = adapter.encode(reversed_item, mode)
                    probe_rows.append({
                        "impl": adapter.name, "mode": mode, "vector_id": vector["id"],
                        "input_order_invariant": reversed_bytes == actual,
                        "forward_hex": actual.hex(), "reversed_hex": reversed_bytes.hex(),
                    })
                except Exception as exc:  # noqa: BLE001
                    probe_rows.append({
                        "impl": adapter.name, "mode": mode, "vector_id": vector["id"],
                        "input_order_invariant": None,
                        "error": f"{type(exc).__name__}: {exc}",
                    })
    return cells, probe_rows


def attribution(cells, impl, mode, probes=()):
    """Which rule does the implementation follow on the discriminating vectors?

    Only discriminating vectors can attribute a rule; controls are excluded so
    that a vacuous agreement cannot be counted as evidence.  The reversed-order
    probe decides whether the encoder sorts at all: a sorting encoder must emit
    the same bytes for both input orders.
    """
    discriminating = set(corpus.discriminating_ids())
    measured = [c for c in cells if c["impl"] == impl and c["mode"] == mode
                and c["vector_id"] in discriminating and c["status"] in
                ("MATCH_4_2_1", "MATCH_4_2_3", "MATCH_BOTH", "DIVERGENT")]
    not_measured = [c for c in cells if c["impl"] == impl and c["mode"] == mode
                    and c["vector_id"] in discriminating and c["status"] not in
                    ("MATCH_4_2_1", "MATCH_4_2_3", "MATCH_BOTH", "DIVERGENT")]
    relevant_probes = [p for p in probes if p["impl"] == impl and p["mode"] == mode]
    invariant_values = [p["input_order_invariant"] for p in relevant_probes
                        if p["input_order_invariant"] is not None]
    input_order_invariant = (
        None if not invariant_values else all(invariant_values)
    )
    counts = {
        "MATCH_4_2_1": sum(c["status"] == "MATCH_4_2_1" for c in measured),
        "MATCH_4_2_3": sum(c["status"] == "MATCH_4_2_3" for c in measured),
        "DIVERGENT": sum(c["status"] == "DIVERGENT" for c in measured),
    }
    matched_ids = {
        "MATCH_4_2_1_ids": [c["vector_id"] for c in measured if c["status"] == "MATCH_4_2_1"],
        "MATCH_4_2_3_ids": [c["vector_id"] for c in measured if c["status"] == "MATCH_4_2_3"],
        "DIVERGENT_ids": [c["vector_id"] for c in measured if c["status"] == "DIVERGENT"],
    }
    if not measured:
        rule = "UNMEASURED"
    elif input_order_invariant is False:
        # Output changed when the input order changed, so the encoder does not
        # sort; whatever rule its bytes match is an accident of insertion order.
        rule = "INSERTION_ORDER"
    elif counts["MATCH_4_2_1"] == len(measured) and counts["MATCH_4_2_3"] == 0:
        rule = "4.2.1"
    elif counts["MATCH_4_2_3"] == len(measured) and counts["MATCH_4_2_1"] == 0:
        rule = "4.2.3"
    elif counts["MATCH_4_2_1"] or counts["MATCH_4_2_3"]:
        rule = "MIXED"
    else:
        rule = "NEITHER"
    return {
        "impl": impl, "mode": mode,
        "discriminating_vectors": len(discriminating),
        "measured": len(measured),
        "not_measured": len(not_measured),
        "input_order_invariant": input_order_invariant,
        **counts,
        **matched_ids,
        "rule": rule,
    }


def measure_raw(adapters):
    """Decoder behaviour on the raw (well-formed and not-well-formed) vectors.

    ``accepted`` is what the decoder did, not a verdict.  For a not-well-formed
    item an acceptance would contradict RFC 8949 Section 10 ("A CBOR decoder, by
    definition, only accepts well-formed CBOR"); for well-formed but invalid
    items Section 5.3 lets the decoder choose between an error marker and
    stopping, so acceptance is reported as observed behaviour only.
    """
    cells = []
    for adapter in adapters:
        for raw in corpus.raw_vectors():
            data = bytes.fromhex(raw["raw_hex"])
            base = {
                "impl": adapter.name,
                "version": adapter.version,
                "vector_id": raw["id"],
                "raw_hex": raw["raw_hex"],
                "expected_well_formed": raw["expected_well_formed"],
                "expected_ordering": raw["expected_ordering"],
            }
            if not hasattr(adapter, "decode"):
                cells.append({**base, "status": "NOT_TESTED", "accepted": None,
                              "error": "no decoder entry point wired for this implementation",
                              "preview": None})
                continue
            result = adapter.decode(data)
            cells.append({
                **base,
                "status": "ACCEPTED" if result["accepted"] else "REJECTED",
                "accepted": result["accepted"],
                "error": result["error"],
                "preview": result["preview"],
            })
    return cells


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", required=True)
    parser.add_argument("--drivers", default=str(HERE / "drivers"))
    parser.add_argument("--skip-cbor2", action="store_true")
    parser.add_argument("--skip-cbor-x", action="store_true")
    parser.add_argument("--skip-ciborium", action="store_true")
    parser.add_argument("--ciborium-version", default=None)
    args = parser.parse_args()

    failures = corpus.validate_corpus()
    if failures:
        print("CORPUS INVALID; refusing to measure libraries")
        for failure in failures:
            print("  -", failure)
        raise SystemExit(2)
    print(f"corpus: {len(corpus.ordering_vectors())} ordering vectors, "
          f"{len(corpus.discriminating_ids())} discriminating, "
          f"{len(corpus.raw_vectors())} raw")

    adapters = []
    if not args.skip_cbor2:
        adapters.append(Cbor2Adapter())
    if not args.skip_cbor_x:
        driver = Path(args.drivers) / "cborx" / "driver.mjs"
        if driver.exists():
            adapters.append(CborXAdapter(driver))
        else:
            print(f"  [skip] cbor-x driver missing: {driver}")
    if not args.skip_ciborium:
        driver = Path(args.drivers) / "ciborium" / "target" / "release" / "cbor-order-driver.exe"
        if driver.exists():
            adapters.append(CiboriumAdapter(driver, args.ciborium_version or "unknown"))
        else:
            print(f"  [skip] ciborium driver missing: {driver}")

    all_cells = []
    all_probes = []
    for adapter in adapters:
        print(f"[impl] {adapter.name} {adapter.version}")
        cells, probes = measure(adapter)
        all_cells.extend(cells)
        all_probes.extend(probes)

    summary = [attribution(all_cells, a.name, m, all_probes) for a in adapters
               for m in ("default", "canonical")]
    raw_cells = measure_raw(adapters)

    payload = {
        "corpus": {
            "ordering_vectors": len(corpus.ordering_vectors()),
            "discriminating_vectors": len(corpus.discriminating_ids()),
            "discriminating_ids": corpus.discriminating_ids(),
            "controls": len(corpus.ordering_vectors()) - len(corpus.discriminating_ids()),
            "raw_vectors": len(corpus.raw_vectors()),
        },
        "cells": all_cells,
        "attribution": summary,
        "input_order_probe": all_probes,
        "raw_decoder_cells": raw_cells,
    }
    Path(args.out).write_text(json.dumps(payload, indent=2), encoding="utf-8")

    print()
    header = f"{'impl':<12} {'mode':<10} {'rule':<18} {'inv':<6} {'421':>4} {'423':>4} {'div':>4} {'n/a':>4}"
    print(header)
    print("-" * len(header))
    for row in summary:
        invariant = {True: "yes", False: "no", None: "?"}[row["input_order_invariant"]]
        print(f"{row['impl']:<12} {row['mode']:<10} {row['rule']:<18} {invariant:<6} "
              f"{row['MATCH_4_2_1']:>4} {row['MATCH_4_2_3']:>4} {row['DIVERGENT']:>4} "
              f"{row['not_measured']:>4}")
    print(f"\nwrote {args.out}")


if __name__ == "__main__":
    main()
