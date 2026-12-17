"""Deterministic, offline tests for the counterexample hunter.

Run from the repository root with either of:

    python math-firehose/tests/test_counterexample.py
    python -m unittest discover -s math-firehose/tests -p "test_counterexample.py"

All scratch (search JSONL logs, written witnesses) goes under
``$FIREHOSE_SCRATCH/cex-tests`` (else ``R:\\firehose\\cex-tests``) and is
removed at teardown.  Expected counts below (12 witness colourings for
K5, 0 for K6, Sidon first witness, 210 sum-free instances) were
verified by running the exhaustive enumerators in ``predicates``.
"""

import itertools
import json
import os
import shutil
import sys
import unittest
from pathlib import Path
from unittest import mock

_MATH_FIREHOSE = Path(__file__).resolve().parents[1]
if str(_MATH_FIREHOSE) not in sys.path:
    sys.path.insert(0, str(_MATH_FIREHOSE))

from counterexample.harness import (  # noqa: E402
    SearchResult,
    default_scratch_dir,
    search,
    write_witness,
)
from counterexample.predicates import (  # noqa: E402
    PREDICATES,
    RamseyPredicate,
    SidonPredicate,
    SumFreePredicate,
    exhaustive_colorings,
    get_predicate,
    has_monochromatic_triangle,
    is_sidon,
    is_sumfree,
)

SCRATCH = Path(os.environ.get("FIREHOSE_SCRATCH") or r"R:\firehose") / "cex-tests"

# Classic K5 extremal colouring: red 5-cycle, blue chords (also a 5-cycle).
K5_CYCLE_RED = ((0, 1), (1, 2), (2, 3), (3, 4), (0, 4))
K5_ALL_EDGES = tuple(itertools.combinations(range(5), 2))


def setUpModule():
    shutil.rmtree(SCRATCH, ignore_errors=True)
    SCRATCH.mkdir(parents=True, exist_ok=True)


def tearDownModule():
    shutil.rmtree(SCRATCH, ignore_errors=True)


class TestRamseyCheckers(unittest.TestCase):
    def test_k5_cycle_colouring_has_no_monochromatic_triangle(self):
        self.assertFalse(has_monochromatic_triangle(K5_CYCLE_RED, 5))
        self.assertFalse(RamseyPredicate(n=5).holds(K5_CYCLE_RED))

    def test_all_blue_and_all_red_colourings_hold(self):
        pred = RamseyPredicate(n=5)
        self.assertTrue(pred.holds(()))  # all blue: 0,1,2 is a blue triangle
        self.assertTrue(pred.holds(K5_ALL_EDGES))  # all red likewise

    def test_json_round_trip_preserves_witness(self):
        pred = RamseyPredicate(n=5)
        data = pred.to_jsonable(K5_CYCLE_RED)
        self.assertEqual(data, [[0, 1], [0, 4], [1, 2], [2, 3], [3, 4]])
        self.assertFalse(pred.holds(pred.from_jsonable(data)))

    def test_k5_exhaustive_space_and_witness_count(self):
        # Verified by running: 1024 colourings, exactly 12 with no
        # monochromatic triangle.
        colourings = list(exhaustive_colorings(5))
        self.assertEqual(len(colourings), 1024)
        witnesses = [c for c in colourings if not has_monochromatic_triangle(c, 5)]
        self.assertEqual(len(witnesses), 12)

    def test_exhaustive_bounded_to_n_at_most_6(self):
        with self.assertRaises(ValueError):
            list(exhaustive_colorings(7))


class TestSidonCheckers(unittest.TestCase):
    def test_known_sidon_set(self):
        self.assertTrue(is_sidon((1, 2, 5, 11)))

    def test_non_sidon_sets(self):
        self.assertFalse(is_sidon((1, 2, 3, 4)))  # 1+3 == 2+2
        self.assertFalse(is_sidon((1, 2, 3)))  # 1+3 == 2+2

    def test_predicate_holds_semantics(self):
        pred = SidonPredicate()
        self.assertFalse(pred.holds((1, 2, 5, 11)))  # witness to the claim
        self.assertTrue(pred.holds((1, 2, 3, 4)))  # not Sidon
        self.assertTrue(pred.holds((1, 2, 5)))  # below size 4: vacuous


class TestSumFreeCheckers(unittest.TestCase):
    def test_known_sumfree_sets(self):
        self.assertTrue(is_sumfree((1, 3, 5, 7, 9)))  # odds: odd+odd=even
        self.assertTrue(is_sumfree((6, 7, 8, 9, 10)))  # min pair sum 12 > 10

    def test_non_sumfree_sets(self):
        # 5+5 == 10, so the interval 5..10 is NOT sum-free.
        self.assertFalse(is_sumfree((5, 6, 7, 8, 9, 10)))
        self.assertFalse(is_sumfree((1, 2, 3)))  # 1+2 == 3

    def test_predicate_holds_semantics(self):
        pred = SumFreePredicate()
        self.assertTrue(pred.holds((5, 6, 7, 8, 9, 10)))  # not sum-free
        self.assertTrue(pred.holds((1, 3, 5, 7, 9)))  # vacuously true off size 6


class TestRegistryAndScratch(unittest.TestCase):
    def test_registry_names(self):
        for name in ("ramsey", "ramsey5", "ramsey6exhaustive", "sidon12", "sumfree10"):
            self.assertIn(name, PREDICATES)
            self.assertIsNotNone(get_predicate(name).holds)

    def test_unknown_predicate_raises(self):
        with self.assertRaises(ValueError):
            get_predicate("nope")

    def test_scratch_dir_from_env(self):
        with mock.patch.dict(os.environ, {"FIREHOSE_SCRATCH": r"R:\firehose"}):
            self.assertEqual(default_scratch_dir(), Path(r"R:\firehose") / "cex")


class TestHarnessSearch(unittest.TestCase):
    def test_ramsey5_exhaustive_finds_first_witness(self):
        result = search(
            RamseyPredicate(n=5), mode="exhaustive", seed=0, scratch_dir=SCRATCH
        )
        self.assertIsNotNone(result.witness)
        self.assertFalse(result.exhausted_space)  # stopped at first witness
        pred = RamseyPredicate(n=5)
        self.assertFalse(pred.holds(pred.from_jsonable(result.witness)))
        # First witness in bitmask order (verified by running).
        self.assertEqual(
            result.witness, [[0, 3], [0, 4], [1, 2], [1, 4], [2, 3]]
        )

    def test_ramsey5_random_finds_witness(self):
        result = search(
            "ramsey5",
            mode="random",
            seed=0,
            max_instances=2000,
            scratch_dir=SCRATCH,
        )
        self.assertIsNotNone(result.witness)
        self.assertLessEqual(result.instances_checked, 2000)
        pred = get_predicate("ramsey5")
        self.assertFalse(pred.holds(pred.from_jsonable(result.witness)))

    def test_ramsey6_exhaustive_capped_first_2000_all_hold(self):
        result = search(
            "ramsey6exhaustive",
            mode="exhaustive",
            seed=0,
            max_instances=2000,
            scratch_dir=SCRATCH,
        )
        self.assertEqual(result.instances_checked, 2000)
        self.assertIsNone(result.witness)
        self.assertFalse(result.exhausted_space)

    def test_ramsey6_exhaustive_full_space_no_witness(self):
        # Verified claim R(3,3)=6 for the coded predicate: all
        # 2^15 = 32768 colourings have a monochromatic triangle.
        result = search(
            "ramsey6exhaustive", mode="exhaustive", seed=0, scratch_dir=SCRATCH
        )
        self.assertEqual(result.instances_checked, 32768)
        self.assertIsNone(result.witness)
        self.assertTrue(result.exhausted_space)

    def test_sidon_exhaustive_first_witness(self):
        result = search(
            SidonPredicate(), mode="exhaustive", seed=0, scratch_dir=SCRATCH
        )
        self.assertEqual(result.witness, [1, 2, 4, 8])
        self.assertEqual(result.instances_checked, 13)
        self.assertFalse(result.exhausted_space)

    def test_tiny_exhaustive_exhausted_flag(self):
        # Capped run on a tiny space: not exhausted.
        capped = search(
            SidonPredicate(),
            mode="exhaustive",
            seed=0,
            max_instances=3,
            scratch_dir=SCRATCH,
        )
        self.assertEqual(capped.instances_checked, 3)
        self.assertIsNone(capped.witness)
        self.assertFalse(capped.exhausted_space)

        # Full run over C(10,6)=210 instances: no size-6 sum-free
        # subset of {1..10} exists (verified by running), so the
        # space is exhausted with no witness.
        full = search(
            SumFreePredicate(), mode="exhaustive", seed=0, scratch_dir=SCRATCH
        )
        self.assertEqual(full.instances_checked, 210)
        self.assertIsNone(full.witness)
        self.assertTrue(full.exhausted_space)

    def test_parallel_random_finds_witness(self):
        result = search(
            "ramsey5",
            mode="random",
            seed=7,
            max_instances=4000,
            workers=2,
            scratch_dir=SCRATCH,
        )
        self.assertIsNotNone(result.witness)
        self.assertGreaterEqual(result.workers, 1)
        pred = get_predicate("ramsey5")
        self.assertFalse(pred.holds(pred.from_jsonable(result.witness)))

    def test_progress_log_written_to_scratch(self):
        search(
            "sidon12", mode="exhaustive", seed=3, max_instances=5, scratch_dir=SCRATCH
        )
        log_path = SCRATCH / "sidon12-3.jsonl"
        self.assertTrue(log_path.exists())
        events = [json.loads(line) for line in log_path.read_text().splitlines()]
        self.assertEqual(events[0]["event"], "start")
        self.assertEqual(events[-1]["event"], "complete")


class TestWriteWitness(unittest.TestCase):
    def test_writes_reverified_witness_file(self):
        result = search(
            "ramsey5", mode="exhaustive", seed=0, scratch_dir=SCRATCH
        )
        out_dir = SCRATCH / "witnesses"
        path = write_witness(result, out_dir)
        self.assertIsNotNone(path)
        self.assertEqual(path.name, "ramsey5-seed0.json")
        payload = json.loads(path.read_text())
        self.assertEqual(
            list(payload),
            [
                "predicate",
                "witness",
                "instances_checked",
                "seed",
                "workers",
                "elapsed_s",
                "checker",
            ],
        )
        self.assertEqual(payload["checker"], "predicates.ramsey5.holds")
        pred = get_predicate(payload["predicate"])
        self.assertFalse(pred.holds(pred.from_jsonable(payload["witness"])))

    def test_no_witness_returns_none_and_writes_nothing(self):
        result = SearchResult(
            predicate_name="ramsey6exhaustive",
            instances_checked=32768,
            witness=None,
            seed=0,
            elapsed_s=0.1,
            workers=1,
            exhausted_space=True,
        )
        out_dir = SCRATCH / "nowitness"
        self.assertIsNone(write_witness(result, out_dir))
        self.assertFalse(out_dir.exists())

    def test_tampered_witness_raises_and_writes_nothing(self):
        # All-blue colouring has a monochromatic triangle, so it cannot
        # be a witness for the ramsey5 claim.
        tampered = SearchResult(
            predicate_name="ramsey5",
            instances_checked=1,
            witness=[list(edge) for edge in K5_ALL_EDGES],
            seed=0,
            elapsed_s=0.1,
            workers=1,
            exhausted_space=False,
        )
        out_dir = SCRATCH / "tampered"
        with self.assertRaises(ValueError):
            write_witness(tampered, out_dir)
        self.assertFalse((out_dir / "ramsey5-seed0.json").exists())

    def test_unknown_predicate_witness_raises(self):
        bogus = SearchResult(
            predicate_name="nope",
            instances_checked=1,
            witness=[1, 2, 5, 11],
            seed=0,
            elapsed_s=0.1,
            workers=1,
            exhausted_space=False,
        )
        with self.assertRaises(ValueError):
            write_witness(bogus, SCRATCH / "bogus")


if __name__ == "__main__":
    unittest.main(verbosity=2)
