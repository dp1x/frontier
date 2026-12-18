"""Offline tests for the witness -> ``OMA.disproof`` conversion pipeline.

Run from the repository root with either of:

    python math-firehose/tests/test_to_disproof.py
    python -m unittest discover -s math-firehose/tests -p "test_to_disproof.py"

Everything is synthetic and offline: hand-written witness JSON, no Lean, no
network.  Temp dirs live under ``$FIREHOSE_SCRATCH/disproof-pipeline`` (else
``R:\\firehose\\disproof-pipeline``) and are removed at teardown.
"""

import contextlib
import io
import json
import os
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

_MATH_FIREHOSE = Path(__file__).resolve().parents[1]
if str(_MATH_FIREHOSE) not in sys.path:
    sys.path.insert(0, str(_MATH_FIREHOSE))

from counterexample.predicates import RamseyPredicate  # noqa: E402
from counterexample.to_disproof import (  # noqa: E402
    WitnessRejected,
    build_disproof,
    load_witness,
    main,
    reverify_witness,
    validate_identifier,
    write_disproof,
)
from lint import lint_text  # noqa: E402

SCRATCH = Path(os.environ.get("FIREHOSE_SCRATCH") or r"R:\firehose") / "disproof-pipeline"

# Classic K5 extremal colouring: red 5-cycle, blue chords (also a 5-cycle).
K5_CYCLE_RED = [[0, 1], [1, 2], [2, 3], [3, 4], [0, 4]]
K5_ALL_EDGES = [[i, j] for i in range(5) for j in range(i + 1, 5)]


def synthetic_witness(**overrides):
    """Hand-written witness JSON shaped exactly like harness.write_witness output."""
    payload = {
        "predicate": "ramsey5",
        "witness": K5_CYCLE_RED,
        "instances_checked": 13,
        "seed": 7,
        "workers": 2,
        "elapsed_s": 0.172,
        "checker": "predicates.ramsey5.holds",
    }
    payload.update(overrides)
    return payload


def setUpModule():
    shutil.rmtree(SCRATCH, ignore_errors=True)
    SCRATCH.mkdir(parents=True, exist_ok=True)


def tearDownModule():
    shutil.rmtree(SCRATCH, ignore_errors=True)


class _PipelineTest(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(
            tempfile.mkdtemp(dir=SCRATCH, prefix=self._testMethodName + "-")
        )
        self.addCleanup(shutil.rmtree, self.tmp, True)

    def write_witness(self, payload=None, name="witness.json"):
        path = self.tmp / name
        text = payload if isinstance(payload, str) else json.dumps(
            synthetic_witness() if payload is None else payload
        )
        path.write_text(text, encoding="utf-8")
        return path

    def out_dir(self):
        return self.tmp / "out"


class LoadWitnessTests(_PipelineTest):
    def test_loads_fields_and_keeps_extra_keys(self):
        path = self.write_witness(synthetic_witness(note="kept"))
        witness = load_witness(path)
        self.assertEqual(witness.path, path)
        self.assertEqual(witness.predicate, "ramsey5")
        self.assertEqual(witness.witness, K5_CYCLE_RED)
        self.assertEqual(witness.checker, "predicates.ramsey5.holds")
        self.assertEqual(witness.seed, 7)
        self.assertEqual(witness.instances_checked, 13)
        self.assertEqual(witness.workers, 2)
        self.assertEqual(witness.extra, {"note": "kept"})

    def test_missing_file_is_rejected(self):
        with self.assertRaises(WitnessRejected):
            load_witness(self.tmp / "absent.json")

    def test_invalid_json_is_rejected(self):
        with self.assertRaises(WitnessRejected):
            load_witness(self.write_witness("{not json"))

    def test_non_object_root_is_rejected(self):
        with self.assertRaises(WitnessRejected):
            load_witness(self.write_witness([1, 2, 3]))

    def test_missing_predicate_is_rejected(self):
        payload = synthetic_witness()
        del payload["predicate"]
        with self.assertRaises(WitnessRejected):
            load_witness(self.write_witness(payload))

    def test_missing_witness_payload_is_rejected(self):
        payload = synthetic_witness()
        del payload["witness"]
        with self.assertRaises(WitnessRejected):
            load_witness(self.write_witness(payload))


class ReverifyWitnessTests(_PipelineTest):
    def test_genuine_witness_is_accepted(self):
        verified = reverify_witness(load_witness(self.write_witness()))
        self.assertEqual(verified.predicate_name, "ramsey5")
        self.assertEqual(
            verified.canonical, ((0, 1), (0, 4), (1, 2), (2, 3), (3, 4))
        )
        self.assertEqual(
            verified.canonical_json,
            [[0, 1], [0, 4], [1, 2], [2, 3], [3, 4]],
        )

    def test_non_counterexample_is_refused(self):
        path = self.write_witness(synthetic_witness(witness=K5_ALL_EDGES))
        with self.assertRaises(WitnessRejected):
            reverify_witness(load_witness(path))

    def test_unknown_predicate_is_refused(self):
        path = self.write_witness(synthetic_witness(predicate="nope"))
        with self.assertRaises(WitnessRejected):
            reverify_witness(load_witness(path))

    def test_undecodable_witness_is_refused(self):
        path = self.write_witness(synthetic_witness(witness=[[0, 0]]))
        with self.assertRaises(WitnessRejected):
            reverify_witness(load_witness(path))

    def test_predicate_instance_override(self):
        path = self.write_witness(synthetic_witness(predicate="unregistered-k5"))
        witness = load_witness(path)
        with self.assertRaises(WitnessRejected):
            reverify_witness(witness)
        verified = reverify_witness(witness, predicate=RamseyPredicate(n=5))
        self.assertEqual(verified.predicate_name, "ramsey5")

    def test_sidon_witness_shape(self):
        path = self.write_witness(
            {"predicate": "sidon12", "witness": [1, 2, 5, 11], "seed": 3}
        )
        verified = reverify_witness(load_witness(path))
        self.assertEqual(verified.predicate_name, "sidon12")
        self.assertEqual(verified.canonical, (1, 2, 5, 11))


class BuildDisproofTests(_PipelineTest):
    def test_exact_format_and_honesty_markers(self):
        candidate = build_disproof(
            self.write_witness(),
            "Toy.ramsey5",
            import_module="FormalConjectures.Toy",
            problem="toy-1",
        )
        text = candidate.lean_text
        self.assertTrue(text.startswith("import FormalConjectures.Toy\n\n"))
        self.assertIn(
            "theorem OMA.disproof : ¬ (type_of% @Toy.ramsey5) := by", text
        )
        self.assertIn("-- Problem: toy-1", text)
        self.assertIn("-- Credit: @dp1x", text)
        self.assertIn("-- WITNESS: ramsey5 counterexample", text)
        self.assertIn("-- TODO(proof):", text)
        # Never a fake proof and never a banned escape hatch.
        for banned in ("sorry", "axiom", "native_decide", "#check", "admit"):
            self.assertNotIn(banned, text)
        self.assertEqual(lint_text(text), [])

    def test_witness_block_contains_canonical_data_and_source(self):
        path = self.write_witness()
        candidate = build_disproof(
            path, "Toy.ramsey5", import_module="FormalConjectures.Toy"
        )
        self.assertIn(f"-- Source: {path}", candidate.lean_text)
        payload = json.dumps([[0, 1], [0, 4], [1, 2], [2, 3], [3, 4]], indent=2)
        for line in payload.splitlines():
            self.assertIn(f"--   {line}", candidate.lean_text)
        self.assertIn("-- Search: seed=7, instances_checked=13, workers=2", candidate.lean_text)

    def test_meta_sidecar_fields(self):
        path = self.write_witness()
        candidate = build_disproof(
            path,
            "Toy.ramsey5",
            import_module="FormalConjectures.Toy",
            problem="toy-1",
        )
        meta = candidate.meta
        self.assertEqual(meta["problem"], "toy-1")
        self.assertEqual(meta["kind"], "disproof")
        self.assertEqual(meta["theorem"], "OMA.disproof")
        self.assertEqual(meta["target"], "type_of% @Toy.ramsey5")
        self.assertEqual(meta["hypotheses"], [])
        self.assertEqual(meta["status"], "skeleton-unproved")
        self.assertFalse(meta["verified"])
        self.assertEqual(meta["witness"]["predicate"], "ramsey5")
        self.assertEqual(meta["witness"]["source"], str(path))
        self.assertEqual(meta["witness"]["checker"], "predicates.ramsey5.holds")
        json.dumps(meta)  # must be JSON-serialisable

    def test_problem_defaults_to_target(self):
        candidate = build_disproof(
            self.write_witness(), "Toy.ramsey5", import_module="M"
        )
        self.assertEqual(candidate.meta["problem"], "Toy.ramsey5")
        self.assertIn("-- Problem: Toy.ramsey5", candidate.lean_text)

    def test_tampered_witness_produces_no_candidate(self):
        path = self.write_witness(synthetic_witness(witness=K5_ALL_EDGES))
        with self.assertRaises(WitnessRejected):
            build_disproof(path, "Toy.ramsey5", import_module="M")

    def test_invalid_target_is_rejected(self):
        path = self.write_witness()
        for bad in ("Toy ramsey", "Toy\nramsey", "@Toy", "Toy.()", "", "Toy..x"):
            with self.assertRaises(ValueError):
                build_disproof(path, bad, import_module="M")

    def test_multiline_problem_or_credit_is_rejected(self):
        path = self.write_witness()
        with self.assertRaises(ValueError):
            build_disproof(path, "T", import_module="M", problem="a\nb")
        with self.assertRaises(ValueError):
            build_disproof(path, "T", import_module="M", credit="@x\n#check")

    def test_validate_identifier(self):
        self.assertEqual(validate_identifier("Erdos64.erdos_64"), "Erdos64.erdos_64")
        self.assertEqual(validate_identifier("«64».x"), "«64».x")
        with self.assertRaises(ValueError):
            validate_identifier("a b")
        with self.assertRaises(ValueError):
            validate_identifier("a..b")


class WriteDisproofTests(_PipelineTest):
    def test_writes_lean_and_meta(self):
        paths = write_disproof(
            self.write_witness(),
            "Toy.ramsey5",
            self.out_dir(),
            import_module="FormalConjectures.Toy",
        )
        self.assertEqual(paths.lean.name, "Toy.ramsey5.disproof.lean")
        self.assertEqual(paths.meta.name, "Toy.ramsey5.disproof.lean.meta.json")
        self.assertTrue(paths.lean.is_file())
        self.assertTrue(paths.meta.is_file())
        meta = json.loads(paths.meta.read_text(encoding="utf-8"))
        self.assertEqual(meta["kind"], "disproof")
        self.assertEqual(meta["target"], "type_of% @Toy.ramsey5")
        self.assertEqual(lint_text(paths.lean.read_text(encoding="utf-8")), [])

    def test_refused_witness_writes_nothing(self):
        path = self.write_witness(synthetic_witness(witness=K5_ALL_EDGES))
        out = self.out_dir()
        with self.assertRaises(WitnessRejected):
            write_disproof(path, "Toy.ramsey5", out, import_module="M")
        self.assertFalse(out.exists())

    def test_unknown_predicate_writes_nothing(self):
        path = self.write_witness(synthetic_witness(predicate="nope"))
        out = self.out_dir()
        with self.assertRaises(WitnessRejected):
            write_disproof(path, "Toy.ramsey5", out, import_module="M")
        self.assertFalse(out.exists())


class CliTests(_PipelineTest):
    def test_cli_success_prints_one_json_line(self):
        path = self.write_witness()
        out = self.out_dir()
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            code = main(
                [
                    "--witness",
                    str(path),
                    "--target",
                    "Toy.ramsey5",
                    "--import-module",
                    "FormalConjectures.Toy",
                    "--out-dir",
                    str(out),
                ]
            )
        self.assertEqual(code, 0)
        summary = json.loads(buf.getvalue())
        self.assertTrue(summary["ok"])
        self.assertEqual(summary["status"], "skeleton-unproved")
        self.assertTrue(Path(summary["lean"]).is_file())
        self.assertTrue(Path(summary["meta"]).is_file())

    def test_cli_refusal_exits_1_and_writes_nothing(self):
        path = self.write_witness(synthetic_witness(witness=K5_ALL_EDGES))
        out = self.out_dir()
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            code = main(
                [
                    "--witness",
                    str(path),
                    "--target",
                    "Toy.ramsey5",
                    "--import-module",
                    "M",
                    "--out-dir",
                    str(out),
                ]
            )
        self.assertEqual(code, 1)
        self.assertFalse(json.loads(err.getvalue())["ok"])
        self.assertFalse(out.exists())


if __name__ == "__main__":
    unittest.main(verbosity=2)
