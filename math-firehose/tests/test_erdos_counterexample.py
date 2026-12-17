"""Tests for the Erdos64 / Erdos19 counterexample predicates.

Run from the repository root with either of:

    python math-firehose/tests/test_erdos_counterexample.py
    python -m unittest discover -s math-firehose/tests -p "test_erdos_counterexample.py"

Statement audit (done by hand against the pinned sources, not from memory):
- Erdos64.erdos_64 (FormalConjectures/ErdosProblems/64.lean @9097e2f...):
  forall finite G, minDegree >= 3 -> exists cycle of length 2^k, k >= 2.
- Erdos19.erdos_19 (FormalConjectures/ErdosProblems/19.lean @9097e2f...):
  forall EFLConfig V n, C.graph.chromaticNumber = n, where EFLConfig is
  n blocks of size n pairwise intersecting in <= 1 vertex covering V.

Where the underlying mathematics is open (Erdos64) the tests assert search
consistency (a reported witness must really violate the coded claim), not
that no witness exists. Erdos19 is a proved theorem (Kang et al. 2021), so
its sampled instances are expected to satisfy the claim.
"""

import itertools
import os
import random
import sys
import unittest
from pathlib import Path

_MATH_FIREHOSE = Path(__file__).resolve().parents[1]
if str(_MATH_FIREHOSE) not in sys.path:
    sys.path.insert(0, str(_MATH_FIREHOSE))

from counterexample.harness import search  # noqa: E402
from counterexample.predicates import (  # noqa: E402
    PREDICATES,
    Erdos19Predicate,
    Erdos64Predicate,
    chromatic_number,
    get_predicate,
    graph_cycle_lengths,
    graph_min_degree,
    is_colorable,
)

SCRATCH = Path(os.environ.get("FIREHOSE_SCRATCH") or r"R:\firehose") / "cex-tests-erdos"

PETERSEN = tuple(sorted({
    (0, 1), (1, 2), (2, 3), (3, 4), (0, 4),  # outer 5-cycle
    (5, 7), (7, 9), (6, 9), (6, 8), (5, 8),  # inner pentagram
    (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),  # spokes
}))
K4 = tuple(itertools.combinations(range(4), 2))
C5 = ((0, 1), (1, 2), (2, 3), (3, 4), (0, 4))


class CycleLengthTests(unittest.TestCase):
    def test_c5_cycle_lengths(self):
        self.assertEqual(graph_cycle_lengths(5, C5), {5})

    def test_k4_cycle_lengths(self):
        self.assertEqual(graph_cycle_lengths(4, K4), {3, 4})

    def test_path_has_no_cycles(self):
        self.assertEqual(graph_cycle_lengths(3, ((0, 1), (1, 2))), set())

    def test_petersen_has_8_cycle(self):
        lengths = graph_cycle_lengths(10, PETERSEN)
        self.assertIn(8, lengths)
        self.assertNotIn(4, lengths)  # girth 5


class Erdos64Tests(unittest.TestCase):
    def setUp(self):
        self.pred = Erdos64Predicate()

    def test_k4_holds(self):
        self.assertEqual(graph_min_degree(4, K4), 3)
        self.assertTrue(self.pred.holds((4, K4)))

    def test_petersen_holds_via_8_cycle(self):
        self.assertEqual(graph_min_degree(10, PETERSEN), 3)
        self.assertTrue(self.pred.holds((10, PETERSEN)))

    def test_low_degree_is_vacuous(self):
        # C5 has no pow2 cycle but min degree 2: antecedent false.
        self.assertTrue(self.pred.holds((5, C5)))

    def test_random_instances_all_min_degree_at_least_3(self):
        rng = random.Random(3)
        instances = list(self.pred.random_instances(rng, 20))
        self.assertEqual(len(instances), 20)
        for n, edges in instances:
            self.assertGreaterEqual(graph_min_degree(n, edges), 3)

    def test_exhaustive_n6_sample_valid_and_holds(self):
        # Every cubic-or-more graph on 6 vertices has a 4-cycle in fact
        # (a girth>=5 cubic needs >= 10 vertices); the enumeration here is
        # the evidence, checked instance by instance.
        sample = list(itertools.islice(self.pred.exhaustive_instances(), 100))
        self.assertEqual(len(sample), 100)
        for n, edges in sample:
            self.assertGreaterEqual(graph_min_degree(n, edges), 3)
            self.assertTrue(self.pred.holds((n, edges)))

    def test_json_roundtrip_and_json_form_holds(self):
        inst = (10, PETERSEN)
        data = self.pred.to_jsonable(inst)
        self.assertEqual(self.pred.from_jsonable(data), inst)
        self.assertEqual(self.pred.holds(data), self.pred.holds(inst))

    def test_registry(self):
        self.assertIn("erdos64", PREDICATES)
        self.assertEqual(get_predicate("erdos64").name, "erdos64")


class Erdos19Tests(unittest.TestCase):
    def setUp(self):
        self.pred = Erdos19Predicate()

    def test_n2_config_holds(self):
        # Two 2-cliques sharing one vertex: a path on 3 vertices, chi = 2.
        self.assertTrue(self.pred.holds((2, ((0, 1), (1, 2)))))

    def test_chromatic_number_k4(self):
        edges = tuple(itertools.combinations(range(4), 2))
        self.assertEqual(chromatic_number(4, edges), 4)
        self.assertFalse(is_colorable(4, edges, 3))
        self.assertTrue(is_colorable(4, edges, 4))

    def test_invalid_configs_raise(self):
        with self.assertRaises(ValueError):
            self.pred.holds((3, ((0, 1), (1, 2), (2, 3))))  # blocks of size 2
        with self.assertRaises(ValueError):
            # Blocks 0 and 1 intersect in {1, 2}: edge-sharing, not EFL.
            self.pred.holds((3, ((0, 1, 2), (1, 2, 3), (3, 4, 5))))

    def test_random_instances_valid_and_hold(self):
        rng = random.Random(7)
        instances = list(self.pred.random_instances(rng, 20))
        self.assertEqual(len(instances), 20)
        for inst in instances:
            # holds() raises on invalid configs; EFL is a proved theorem,
            # so every valid sampled config must satisfy chi == n.
            self.assertTrue(self.pred.holds(inst))

    def test_exhaustive_n2_all_hold(self):
        instances = list(self.pred.exhaustive_instances())
        self.assertGreater(len(instances), 0)
        for inst in instances:
            self.assertTrue(self.pred.holds(inst))

    def test_json_roundtrip(self):
        inst = (2, ((0, 1), (1, 2)))
        data = self.pred.to_jsonable(inst)
        self.assertEqual(self.pred.from_jsonable(data), inst)
        self.assertEqual(self.pred.holds(data), self.pred.holds(inst))

    def test_registry(self):
        self.assertIn("erdos19", PREDICATES)
        self.assertEqual(get_predicate("erdos19").name, "erdos19")


class HarnessIntegrationTests(unittest.TestCase):
    def test_search_erdos64_consistency(self):
        result = search(
            "erdos64", mode="random", seed=11, max_instances=25, workers=1,
            scratch_dir=SCRATCH,
        )
        self.assertEqual(result.instances_checked, 25)
        if result.witness is not None:
            pred = Erdos64Predicate()
            n, edges = pred.from_jsonable(result.witness)
            self.assertGreaterEqual(graph_min_degree(n, edges), 3)
            self.assertFalse(pred.holds(result.witness))

    def test_search_erdos19_consistency(self):
        result = search(
            "erdos19", mode="random", seed=11, max_instances=25, workers=1,
            scratch_dir=SCRATCH,
        )
        self.assertEqual(result.instances_checked, 25)
        if result.witness is not None:
            self.assertFalse(Erdos19Predicate().holds(result.witness))


if __name__ == "__main__":
    unittest.main(verbosity=2)
