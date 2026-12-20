"""Parity test: compiled Rust cycle scanner vs the pure-Python reference.

The Rust extractor (``math-firehose/counterexample/ramsey_rs``) only changes
speed, never semantics, so it must agree with ``ramsey_c9.collect_cycles`` on
the exact edge tuples.  The binary is a build product: set
``FIREHOSE_CYCLE_BIN`` to its path (CI does) or the test is skipped.
"""

import os
import random
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "math-firehose" / "counterexample"))

import ramsey_c9  # noqa: E402

BIN = os.environ.get("FIREHOSE_CYCLE_BIN") or str(
    ROOT / "math-firehose" / "counterexample" / "ramsey_rs" /
    "target" / "release" / ("cycle_scan.exe" if os.name == "nt" else "cycle_scan"))


class RustCycleScanParityTest(unittest.TestCase):
    @unittest.skipUnless(os.path.exists(BIN),
                         f"compiled cycle scanner not built: {BIN}")
    def test_random_graphs_match_python(self):
        rng = random.Random(7)
        checks = 0
        for n in (6, 8, 10, 12, 14):
            for length in (3, 4, 5, 6):
                if length > n:
                    continue
                for _trial in range(4):
                    p = rng.choice((0.2, 0.4, 0.6))
                    adj = [set() for _ in range(n)]
                    for i in range(n):
                        for j in range(i + 1, n):
                            if rng.random() < p:
                                adj[i].add(j)
                                adj[j].add(i)
                    py, py_ex = ramsey_c9.collect_cycles(n, adj, length)
                    rs, rs_ex = ramsey_c9.collect_cycles(
                        n, adj, length, binary=BIN)
                    self.assertEqual(set(py), set(rs), (n, length))
                    self.assertEqual(py_ex, rs_ex, (n, length))
                    checks += 1
        self.assertGreater(checks, 40)

    @unittest.skipUnless(os.path.exists(BIN),
                         f"compiled cycle scanner not built: {BIN}")
    def test_truncation_and_budget(self):
        n, length = 12, 5
        adj = [set(range(n)) - {i} for i in range(n)]
        py, _ = ramsey_c9.collect_cycles(n, adj, length, max_cycles=5)
        rs, _ = ramsey_c9.collect_cycles(n, adj, length, max_cycles=5,
                                        binary=BIN)
        self.assertEqual(len(py), 5)
        self.assertEqual(len(rs), 5)
        _py, py_ex = ramsey_c9.collect_cycles(n, adj, length, node_budget=50)
        _rs, rs_ex = ramsey_c9.collect_cycles(n, adj, length, node_budget=50,
                                              binary=BIN)
        self.assertTrue(py_ex)
        self.assertTrue(rs_ex)


if __name__ == "__main__":
    unittest.main()
