"""Offline unit tests for counterexample/cex_sweep.py (no pysat/nauty needed)."""

import json
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE.parent / "counterexample"))

import cex_sweep as cs


class Graph6Tests(unittest.TestCase):
    def test_empty_graph(self):
        # n=4 -> header 'C' (4+63); six edge bits 0 -> one '?' group.
        self.assertEqual(cs.decode_graph6("C?"), (4, ()))

    def test_single_edge(self):
        # edge (0,1) is the first bit: 100000 -> 32 -> '32+63' = '_'.
        self.assertEqual(cs.decode_graph6("C_"), (4, ((0, 1),)))

    def test_truncated_payload(self):
        with self.assertRaises(ValueError):
            cs.decode_graph6("C")

    def test_nauty_column_major_order(self):
        # nauty formats.txt example: n=5, edges 0-2, 0-4, 1-3, 3-4 is "DQc".
        self.assertEqual(cs.decode_graph6("DQc"),
                         (5, ((0, 2), (0, 4), (1, 3), (3, 4))))

    def test_empty_string(self):
        with self.assertRaises(ValueError):
            cs.decode_graph6("")


class Pow2CycleTests(unittest.TestCase):
    def test_square_has_4_cycle(self):
        edges = ((0, 1), (1, 2), (2, 3), (0, 3))
        cycle = cs.find_pow2_cycle(4, edges)
        self.assertIsNotNone(cycle)
        self.assertEqual(len(cycle), 4)

    def test_triangle_is_not_pow2(self):
        edges = ((0, 1), (1, 2), (0, 2))
        self.assertIsNone(cs.find_pow2_cycle(3, edges))

    def test_triangle_plus_square(self):
        edges = ((0, 1), (1, 2), (0, 2), (2, 3), (3, 4), (4, 5), (5, 2))
        cycle = cs.find_pow2_cycle(6, edges)
        self.assertIsNotNone(cycle)
        self.assertEqual(len(cycle), 4)

    def test_hexagon_only(self):
        edges = tuple((i, (i + 1) % 6) for i in range(6))
        self.assertIsNone(cs.find_pow2_cycle(6, edges))

    def test_octagon(self):
        edges = tuple((i, (i + 1) % 8) for i in range(8))
        cycle = cs.find_pow2_cycle(8, edges)
        self.assertIsNotNone(cycle)
        self.assertEqual(len(cycle), 8)

    def test_collect_cycles_k4_has_three_squares(self):
        edges = tuple((i, j) for i in range(4) for j in range(i + 1, 4))
        cycles = cs._collect_cycles(4, edges, 4)
        self.assertEqual(len(cycles), 3)
        self.assertEqual(len(set(cycles)), 3)

    def test_collect_cycles_cap(self):
        edges = tuple((i, j) for i in range(5) for j in range(i + 1, 5))
        self.assertEqual(len(cs._collect_cycles(5, edges, 4, max_cycles=2)), 2)

    def test_collect_cycles_none_for_triangle(self):
        self.assertEqual(cs._collect_cycles(3, ((0, 1), (1, 2), (0, 2)), 4), [])


class Erdos64CnfTests(unittest.TestCase):
    def test_clause_counts(self):
        n = 6
        edges, var, clauses = cs._erdos64_degree_and_c4(n)
        self.assertEqual(len(edges), n * (n - 1) // 2)
        degree = n * ((n - 1) * (n - 2) // 2)  # C(n-1,2) clauses per vertex
        self.assertEqual(sum(1 for c in clauses if len(c) == n - 3), degree)
        four_cycles = 3 * (n * (n - 1) * (n - 2) * (n - 3) // 24)
        self.assertEqual(sum(1 for c in clauses if len(c) == 4), four_cycles)
        for clause in clauses:
            for lit in clause:
                self.assertTrue(1 <= abs(lit) <= len(edges))

    def test_clause_counts_n20(self):
        edges, _var, clauses = cs._erdos64_degree_and_c4(20)
        # C(19,2)*20 degree clauses + 3*C(20,4) C4 clauses
        expected = 19 * 18 // 2 * 20 + 3 * (20 * 19 * 18 * 17 // 24)
        self.assertEqual(len(clauses), expected)


class TargetDispatchTests(unittest.TestCase):
    def test_unknown_target(self):
        with self.assertRaises(ValueError):
            cs.run_target("nope", 0, 1)

    def test_bad_shard(self):
        with self.assertRaises(ValueError):
            cs.run_target("erdos64", 5, 5)

    @unittest.skipIf(cs.has_pysat(), "python-sat installed: not the fallback path")
    def test_erdos64_unsupported_without_pysat(self):
        summary = cs.run_target("erdos64", 0, 1, n_min=5, n_max=5)
        self.assertEqual(summary["status"], "unsupported")

    @unittest.skipIf(cs.has_pysat(), "python-sat installed")
    def test_efl_unsupported_without_pysat(self):
        self.assertEqual(cs.run_target("efl", 0, 1)["status"], "unsupported")

    @unittest.skipUnless(cs.has_pysat(), "python-sat not installed")
    def test_erdos64_real_solve_if_pysat(self):
        summary = cs.run_target("erdos64", 0, 1, n_min=6, n_max=6,
                                time_limit_s=20)
        statuses = {r["status"] for r in summary["results"]}
        self.assertTrue(statuses <= {"unsat", "witness", "timeout", "unknown"},
                        statuses)

    @unittest.skipIf(cs.shutil.which("geng") is not None, "nauty installed")
    def test_geng_unsupported_without_nauty(self):
        summary = cs.geng_shard(6, 0, 1)
        self.assertEqual(summary["status"], "unsupported")

    def test_ramsey_targets_registered(self):
        for target in ("ramsey-c9", "ramsey-c10"):
            self.assertIn(target, cs.TARGETS)
            self.assertEqual(cs.TARGETS[target]["requires"], ("pysat",))

    @unittest.skipIf(cs.has_pysat(), "python-sat installed: not the fallback path")
    def test_ramsey_c9_unsupported_without_pysat(self):
        summary = cs.run_target("ramsey-c9", 0, 1, n=32)
        self.assertEqual(summary["status"], "unsupported")
        self.assertEqual(summary["target"], "ramsey-c9")

    @unittest.skipIf(cs.has_pysat(), "python-sat installed")
    def test_ramsey_c10_unsupported_without_pysat(self):
        summary = cs.run_target("ramsey-c10", 0, 1, n=20)
        self.assertEqual(summary["status"], "unsupported")
        self.assertEqual(summary["target"], "ramsey-c10")


class RamseyWitnessSafetyTests(unittest.TestCase):
    """The ramsey persist path must re-validate before writing anything."""

    @staticmethod
    def _summary(target, n, cycle_length, coloring):
        return {"target": target, "n": n, "colors": 3,
                "cycle_length": cycle_length, "status": "sat",
                "coloring": coloring}

    def test_persists_valid_witness(self):
        # K5 has no 9-cycle, so any proper 3-colouring is valid for C9.
        coloring = [[i, j, 0] for i in range(5) for j in range(i + 1, 5)]
        result = self._summary("ramsey-c9", 5, 9, coloring)
        with tempfile.TemporaryDirectory() as tmp:
            cs._persist_witness(result, tmp, seed=0, shard=0)
            path = Path(tmp) / "ramsey-c9-shard0.json"
            self.assertTrue(path.exists())
            payload = json.loads(path.read_text(encoding="utf-8"))
            self.assertTrue(payload["witness_validated"])
            self.assertEqual(len(payload["coloring"]), 10)

    def test_rejects_monochromatic_cycle(self):
        # K9 all red contains a monochromatic C9: must not be written.
        coloring = [[i, j, 0] for i in range(9) for j in range(i + 1, 9)]
        result = self._summary("ramsey-c9", 9, 9, coloring)
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(ValueError):
                cs._persist_witness(result, tmp, seed=0, shard=0)
            self.assertEqual(list(Path(tmp).iterdir()), [])

    def test_rejects_incomplete_colouring(self):
        result = self._summary("ramsey-c10", 10, 10, [[0, 1, 0]])
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(ValueError):
                cs._persist_witness(result, tmp, seed=0, shard=0)
            self.assertEqual(list(Path(tmp).iterdir()), [])

    def test_rejects_out_of_range_colour(self):
        coloring = [[i, j, 7] for i in range(4) for j in range(i + 1, 4)]
        result = self._summary("ramsey-c9", 4, 9, coloring)
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(ValueError):
                cs._persist_witness(result, tmp, seed=0, shard=0)
            self.assertEqual(list(Path(tmp).iterdir()), [])


class WitnessSafetyTests(unittest.TestCase):
    def test_refuses_non_counterexample(self):
        # K4 has a 4-cycle, so it is not an Erdos #64 counterexample.
        result = {"target": "erdos64", "n": 4,
                  "edges": [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]]}
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(ValueError):
                cs._persist_witness(result, tmp, seed=0, shard=0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
