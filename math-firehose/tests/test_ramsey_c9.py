"""Offline unit tests for counterexample/ramsey_c9.py (no python-sat needed).

Covers: cycle enumeration/counting, CNF construction (exactly-one colouring,
symmetry breaking, eager mono-C9 clauses), and witness validation.  The
PySAT-dependent search is only exercised for its graceful ``unsupported``
fallback; real solver runs belong to CI.
"""

import contextlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE.parent / "counterexample"))

import ramsey_c9 as rc  # noqa: E402


def complete_graph(n):
    return [set(range(n)) - {vertex} for vertex in range(n)]


def two_colour_k5():
    """K5 edge colouring with no monochromatic triangle (red/blue C5s)."""
    red = {(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)}
    return [(i, j, 0 if (i, j) in red else 1)
            for i in range(5) for j in range(i + 1, 5)]


def clause_satisfied(clause, true_vars):
    return any((literal > 0) == (abs(literal) in true_vars) for literal in clause)


class CycleEnumerationTests(unittest.TestCase):
    def test_cycle_count_formula(self):
        self.assertEqual(rc.cycle_count(9, 9), 20160)
        self.assertEqual(rc.cycle_count(10, 5), 3024)
        self.assertEqual(rc.cycle_count(4, 3), 4)
        self.assertEqual(rc.cycle_count(3, 9), 0)
        self.assertEqual(rc.cycle_count(9, 2), 0)

    def test_enumerates_all_k9_hamiltonian_cycles(self):
        cycles, exhausted = rc.collect_cycles(9, complete_graph(9), 9)
        self.assertFalse(exhausted)
        self.assertEqual(len(cycles), 20160)
        self.assertEqual(len(set(cycles)), 20160)
        for cycle in cycles[:100]:
            self.assertEqual(len(cycle), 9)
            degree = {}
            for i, j in cycle:
                self.assertLess(i, j)
                degree[i] = degree.get(i, 0) + 1
                degree[j] = degree.get(j, 0) + 1
            self.assertEqual(len(degree), 9)
            self.assertTrue(all(d == 2 for d in degree.values()))

    def test_k10_five_cycles(self):
        cycles, exhausted = rc.collect_cycles(10, complete_graph(10), 5)
        self.assertFalse(exhausted)
        self.assertEqual(len(cycles), 3024)

    def test_max_cycles_cap(self):
        cycles, exhausted = rc.collect_cycles(
            9, complete_graph(9), 9, max_cycles=7)
        self.assertEqual(len(cycles), 7)
        self.assertFalse(exhausted)

    def test_node_budget_exhaustion(self):
        cycles, exhausted = rc.collect_cycles(
            9, complete_graph(9), 9, node_budget=5)
        self.assertTrue(exhausted)
        self.assertLess(len(cycles), 20160)

    def test_bipartite_has_no_odd_cycle(self):
        # K_{8,8}: 16 vertices, bipartite -> no C9.  Without the bipartite
        # prune this DFS would be astronomically large.
        adjacency = [set() for _ in range(16)]
        for i in range(8):
            for j in range(8, 16):
                adjacency[i].add(j)
                adjacency[j].add(i)
        cycles, exhausted = rc.collect_cycles(16, adjacency, 9)
        self.assertEqual(cycles, [])
        self.assertFalse(exhausted)

    def test_short_components_have_no_cycle(self):
        # Two disjoint K4 cliques: no 5-cycle anywhere.
        adjacency = [set() for _ in range(8)]
        for block in (range(4), range(4, 8)):
            for i in block:
                for j in block:
                    if i != j:
                        adjacency[i].add(j)
        cycles, exhausted = rc.collect_cycles(8, adjacency, 5)
        self.assertEqual(cycles, [])
        self.assertFalse(exhausted)

    def test_length_beyond_n(self):
        self.assertEqual(rc.collect_cycles(5, complete_graph(5), 9),
                         ([], False))
        self.assertEqual(rc.collect_cycles(5, complete_graph(5), 2),
                         ([], False))


class CnfTests(unittest.TestCase):
    def test_edge_variables(self):
        cnf = rc.RamseyCnf(6, colors=3, cycle_length=5, symmetry=False)
        self.assertEqual(len(cnf.edges), 15)
        self.assertEqual(cnf.n_vars, 45)
        self.assertEqual(sorted(cnf.var.values()), list(range(1, 46)))
        self.assertEqual(cnf.edge_var(3, 1, 2), cnf.edge_var(1, 3, 2))

    def test_exactly_one_colour_per_edge(self):
        cnf = rc.RamseyCnf(6, colors=3, cycle_length=5, symmetry=False)
        at_least = [clause for clause in cnf.clauses
                    if len(clause) == 3 and all(lit > 0 for lit in clause)]
        self.assertEqual(len(at_least), 15)
        expected = {frozenset(cnf.edge_var(i, j, c) for c in range(3))
                    for i, j in cnf.edges}
        self.assertEqual({frozenset(clause) for clause in at_least}, expected)
        binary = [clause for clause in cnf.clauses if len(clause) == 2]
        self.assertEqual(len(binary), 15 * 3)
        self.assertTrue(all(lit < 0 for clause in binary for lit in clause))

    def test_symmetry_clauses(self):
        base = rc.RamseyCnf(6, colors=3, cycle_length=5, symmetry=False)
        cnf = rc.RamseyCnf(6, colors=3, cycle_length=5, symmetry=True)
        self.assertEqual(len(cnf.clauses) - len(base.clauses),
                         1 + 3 * (6 - 2))
        units = [clause for clause in cnf.clauses if len(clause) == 1]
        self.assertEqual(units, [[cnf.edge_var(0, 1, 0)]])
        # Monotone star: green before red is forbidden, red before blue is not.
        self.assertIn([-cnf.edge_var(0, 2, 2), -cnf.edge_var(0, 3, 0)],
                      cnf.clauses)
        self.assertNotIn([-cnf.edge_var(0, 1, 0), -cnf.edge_var(0, 2, 1)],
                         cnf.clauses)

    def test_cycle_clause_is_negative_on_every_cycle_edge(self):
        cnf = rc.RamseyCnf(4, colors=2, cycle_length=3, symmetry=False)
        cycle = ((0, 1), (1, 2), (0, 2))
        self.assertEqual(
            cnf.cycle_clause(cycle, 1),
            [-cnf.edge_var(0, 1, 1), -cnf.edge_var(1, 2, 1),
             -cnf.edge_var(0, 2, 1)])

    def test_eager_clause_counts(self):
        cnf = rc.RamseyCnf(6, colors=3, cycle_length=5, symmetry=False)
        self.assertEqual(cnf.add_all_cycles(), 72)
        lengths = {}
        for clause in cnf.clauses:
            lengths[len(clause)] = lengths.get(len(clause), 0) + 1
        self.assertEqual(lengths, {3: 15, 2: 45, 5: 216})

    def test_eager_refuses_truncation(self):
        cnf = rc.RamseyCnf(6, colors=3, cycle_length=5, symmetry=False)
        with self.assertRaises(ValueError):
            cnf.add_all_cycles(max_cycles=10)

    def test_all_literals_in_range(self):
        cnf = rc.RamseyCnf(6, colors=3, cycle_length=5)
        cnf.add_all_cycles()
        for clause in cnf.clauses:
            self.assertTrue(clause)
            for literal in clause:
                self.assertTrue(1 <= abs(literal) <= cnf.n_vars)

    def test_cnf_accepts_known_k5_colouring(self):
        cnf = rc.RamseyCnf(5, colors=2, cycle_length=3, symmetry=False)
        cnf.add_all_cycles()
        true_vars = {cnf.edge_var(i, j, c) for i, j, c in two_colour_k5()}
        self.assertEqual(len(true_vars), 10)
        for clause in cnf.clauses:
            self.assertTrue(clause_satisfied(clause, true_vars), clause)

    def test_cnf_rejects_monochromatic_k6(self):
        cnf = rc.RamseyCnf(6, colors=1, cycle_length=3, symmetry=False)
        cnf.add_all_cycles()
        true_vars = {cnf.edge_var(i, j, 0)
                     for i in range(6) for j in range(i + 1, 6)}
        self.assertTrue(any(not clause_satisfied(clause, true_vars)
                            for clause in cnf.clauses))


class RainbowTriangleCnfTests(unittest.TestCase):
    def test_rainbow_units(self):
        cnf = rc.RamseyCnf(6, colors=3, cycle_length=5, symmetry=False,
                           rainbow_triangle=True)
        units = [clause for clause in cnf.clauses if len(clause) == 1]
        self.assertEqual(units, [[cnf.edge_var(0, 1, 0)],
                                 [cnf.edge_var(0, 2, 1)],
                                 [cnf.edge_var(1, 2, 2)]])

    def test_rainbow_needs_three_colours(self):
        with self.assertRaises(ValueError):
            rc.RamseyCnf(6, colors=2, cycle_length=5, symmetry=False,
                         rainbow_triangle=True)

    def test_rainbow_needs_triangle(self):
        with self.assertRaises(ValueError):
            rc.RamseyCnf(2, colors=3, cycle_length=5, symmetry=False,
                         rainbow_triangle=True)

    def test_rainbow_plus_symmetry_sorts_only_vertices_3_onwards(self):
        base = rc.RamseyCnf(6, colors=3, cycle_length=5, symmetry=False)
        cnf = rc.RamseyCnf(6, colors=3, cycle_length=5, symmetry=True,
                           rainbow_triangle=True)
        # 3 pinned units + 3 order clauses for each of the pairs (3,4), (4,5).
        self.assertEqual(len(cnf.clauses) - len(base.clauses), 3 + 3 * 2)
        self.assertIn([-cnf.edge_var(0, 3, 2), -cnf.edge_var(0, 4, 0)],
                      cnf.clauses)
        # The pinned vertex 2 is never ordered against vertex 3: a rainbow
        # triangle does not guarantee (0,2) is minimal among non-red edges.
        for high in (1, 2):
            for low in range(high):
                self.assertNotIn(
                    [-cnf.edge_var(0, 2, high), -cnf.edge_var(0, 3, low)],
                    cnf.clauses)

    def test_rainbow_units_do_not_certify_a_bad_witness(self):
        # Nearly all-red K9 with the pinned triangle made rainbow: every base
        # CNF clause holds, yet the red Hamiltonian cycle makes the colouring
        # invalid.  Only validate_witness may certify a witness.
        colour = {(i, j): 0 for i in range(9) for j in range(i + 1, 9)}
        colour[(0, 2)] = 1
        colour[(1, 2)] = 2
        coloring = [(i, j, c) for (i, j), c in sorted(colour.items())]
        cnf = rc.RamseyCnf(9, colors=3, cycle_length=9, symmetry=False,
                           rainbow_triangle=True)
        true_vars = {cnf.edge_var(i, j, c) for i, j, c in coloring}
        for clause in cnf.clauses:
            self.assertTrue(clause_satisfied(clause, true_vars), clause)
        ok, reason, cycle = rc.validate_witness(
            9, coloring, colors=3, cycle_length=9)
        self.assertFalse(ok)
        self.assertIn("monochromatic C9", reason)
        self.assertIsNotNone(cycle)


class WitnessValidationTests(unittest.TestCase):
    def test_k5_two_colouring_without_mono_triangle(self):
        ok, reason, cycle = rc.validate_witness(
            5, two_colour_k5(), colors=2, cycle_length=3)
        self.assertTrue(ok, reason)
        self.assertIsNone(cycle)

    def test_k6_all_red_has_mono_triangle(self):
        coloring = [(i, j, 0) for i in range(6) for j in range(i + 1, 6)]
        ok, reason, cycle = rc.validate_witness(
            6, coloring, colors=2, cycle_length=3)
        self.assertFalse(ok)
        self.assertIn("monochromatic C3", reason)
        self.assertIsNotNone(cycle)
        self.assertEqual(len(cycle), 3)

    def test_monochromatic_c9_detected(self):
        coloring = [(i, j, 0) for i in range(9) for j in range(i + 1, 9)]
        ok, reason, cycle = rc.validate_witness(
            9, coloring, colors=3, cycle_length=9)
        self.assertFalse(ok)
        self.assertIn("monochromatic C9", reason)
        self.assertEqual(len(cycle), 9)

    def test_clique_union_and_bipartite_classes_have_no_c9(self):
        # Red: two K8 cliques.  Blue: K_{8,8} (bipartite -> no odd cycle).
        coloring = []
        for i in range(16):
            for j in range(i + 1, 16):
                same_block = i // 8 == j // 8
                coloring.append((i, j, 0 if same_block else 1))
        ok, reason, _cycle = rc.validate_witness(
            16, coloring, colors=2, cycle_length=9)
        self.assertTrue(ok, reason)

    def test_missing_edges_rejected(self):
        ok, reason, _cycle = rc.validate_witness(
            4, [(0, 1, 0)], colors=2, cycle_length=3)
        self.assertFalse(ok)
        self.assertIn("edges", reason)

    def test_duplicate_edge_rejected(self):
        ok, reason, _cycle = rc.validate_witness(
            3, [(0, 1, 0), (0, 1, 1), (0, 2, 0), (1, 2, 0)],
            colors=2, cycle_length=3)
        self.assertFalse(ok)
        self.assertIn("twice", reason)

    def test_out_of_range_colour_rejected(self):
        coloring = [(i, j, 1) for i in range(3) for j in range(i + 1, 3)]
        ok, reason, _cycle = rc.validate_witness(
            3, coloring, colors=1, cycle_length=3)
        self.assertFalse(ok)
        self.assertIn("outside range", reason)

    def test_budget_exhaustion_is_not_valid(self):
        coloring = [(i, j, 0) for i in range(9) for j in range(i + 1, 9)]
        ok, reason, _cycle = rc.validate_witness(
            9, coloring, colors=1, cycle_length=9, node_budget=5)
        self.assertFalse(ok)
        self.assertIn("unverified", reason)


class MissingPysatTests(unittest.TestCase):
    def setUp(self):
        if rc.has_pysat():
            self.skipTest("python-sat installed: not the fallback path")

    def test_solve_reports_unsupported(self):
        summary = rc.solve(9, time_limit_s=1)
        self.assertEqual(summary["status"], "unsupported")
        self.assertIn("install python-sat", summary["error"])

    def test_main_prints_unsupported_and_writes_json(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "result.json"
            stderr = io.StringIO()
            with contextlib.redirect_stderr(stderr):
                code = rc.main(["--n", "9", "--time-limit", "1",
                                "--out", str(out)])
            self.assertEqual(code, 2)
            self.assertIn("unsupported: install python-sat", stderr.getvalue())
            payload = json.loads(out.read_text(encoding="utf-8"))
            self.assertEqual(payload["status"], "unsupported")
            self.assertEqual(payload["n"], 9)
            self.assertEqual(payload["colors"], 3)

    def test_solve_reports_unsupported_with_rainbow(self):
        summary = rc.solve(9, time_limit_s=1, rainbow_triangle=True)
        self.assertEqual(summary["status"], "unsupported")
        self.assertTrue(summary["rainbow_triangle"])

    def test_main_rainbow_flag_prints_unsupported_and_writes_json(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "result.json"
            stderr = io.StringIO()
            with contextlib.redirect_stderr(stderr):
                code = rc.main(["--n", "9", "--time-limit", "1",
                                "--rainbow-triangle", "--out", str(out)])
            self.assertEqual(code, 2)
            self.assertIn("unsupported: install python-sat", stderr.getvalue())
            payload = json.loads(out.read_text(encoding="utf-8"))
            self.assertEqual(payload["status"], "unsupported")
            self.assertTrue(payload["rainbow_triangle"])
            self.assertTrue(payload["symmetry"])


class _FakeLimitedUnsupportedSolver:
    """Mimics PySAT CaDiCaL195: solve_limited raises NotImplementedError."""

    def __init__(self, answer):
        self.answer = answer
        self.limited_calls = 0
        self.solve_calls = 0
        self.cleared = 0

    def solve_limited(self, expect_interrupt=False):
        self.limited_calls += 1
        raise NotImplementedError(
            "Limited solve is currently unsupported by CaDiCaL.")

    def solve(self):
        self.solve_calls += 1
        return self.answer

    def interrupt(self):
        pass

    def clear_interrupt(self):
        self.cleared += 1


class _FakeLimitedSolver:
    def __init__(self):
        self.solve_calls = 0

    def solve_limited(self, expect_interrupt=False):
        return True

    def solve(self):
        self.solve_calls += 1
        return False

    def interrupt(self):
        pass


class _FakeNoClearInterruptSolver(_FakeLimitedUnsupportedSolver):
    """CaDiCaL also raises from clear_interrupt (seen in CI run 50543685981)."""

    def clear_interrupt(self):
        raise NotImplementedError(
            "Limited solve is currently unsupported by CaDiCaL.")


class SolveFallbackTests(unittest.TestCase):
    """PySAT-free: the limited-solve fallback runs on fake solvers."""

    def test_fallback_returns_model(self):
        fake = _FakeLimitedUnsupportedSolver([1, -2, 3])
        answer, limited = rc._solve_once(fake, 5.0)
        self.assertEqual(answer, [1, -2, 3])
        self.assertFalse(limited)
        self.assertEqual(fake.limited_calls, 1)
        self.assertEqual(fake.solve_calls, 1)
        self.assertEqual(fake.cleared, 1)

    def test_fallback_preserves_unsat(self):
        fake = _FakeLimitedUnsupportedSolver(False)
        answer, limited = rc._solve_once(fake, 5.0)
        self.assertIs(answer, False)
        self.assertFalse(limited)

    def test_fallback_preserves_unknown(self):
        fake = _FakeLimitedUnsupportedSolver(None)
        answer, limited = rc._solve_once(fake, 5.0)
        self.assertIsNone(answer)
        self.assertFalse(limited)

    def test_limited_path_when_supported(self):
        fake = _FakeLimitedSolver()
        answer, limited = rc._solve_once(fake, 5.0)
        self.assertIs(answer, True)
        self.assertTrue(limited)
        self.assertEqual(fake.solve_calls, 0)

    def test_clear_interrupt_not_implemented_is_ignored(self):
        fake = _FakeNoClearInterruptSolver(False)
        answer, limited = rc._solve_once(fake, 5.0)
        self.assertIs(answer, False)
        self.assertFalse(limited)


@unittest.skipUnless(rc.has_pysat(), "python-sat not installed")
class RainbowSolveTests(unittest.TestCase):
    def test_rainbow_witness_still_validates(self):
        solvers = rc.available_solvers()
        solver = ("cadical195" if "cadical195" in solvers
                  else (solvers[0] if solvers else "cadical195"))
        summary = rc.solve(4, colors=3, cycle_length=3, time_limit_s=30,
                           solver_name=solver, rainbow_triangle=True)
        self.assertEqual(summary["status"], "sat", summary)
        ok, reason, _cycle = rc.validate_witness(
            4, summary["coloring"], colors=3, cycle_length=3)
        self.assertTrue(ok, reason)
        edge_colour = {(i, j): c for i, j, c in summary["coloring"]}
        self.assertEqual(
            (edge_colour[(0, 1)], edge_colour[(0, 2)], edge_colour[(1, 2)]),
            (0, 1, 2))

    def test_rainbow_with_two_colours_is_an_error(self):
        summary = rc.solve(6, colors=2, cycle_length=5, time_limit_s=10,
                           rainbow_triangle=True)
        self.assertEqual(summary["status"], "error")
        self.assertIn("rainbow_triangle", summary["error"])

    def test_summary_records_limited_solve(self):
        solvers = rc.available_solvers()
        solver = ("cadical195" if "cadical195" in solvers
                  else (solvers[0] if solvers else "cadical195"))
        summary = rc.solve(4, colors=3, cycle_length=3, time_limit_s=30,
                           solver_name=solver)
        self.assertIn("limited_solve", summary)
        self.assertIsInstance(summary["limited_solve"], bool)


if __name__ == "__main__":
    unittest.main(verbosity=2)
