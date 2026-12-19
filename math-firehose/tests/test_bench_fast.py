"""Offline unit tests for counterexample/bench_fast.py (no compiler/nauty)."""

import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE.parent / "counterexample"))

import bench_fast as bf


class Graph6Tests(unittest.TestCase):
    def test_nauty_documented_example(self):
        n, edges = bf.decode_graph6("DQc")
        self.assertEqual((n, edges), (5, ((0, 2), (0, 4), (1, 3), (3, 4))))
        self.assertEqual(bf.encode_graph6(n, edges), "DQc")

    def test_exact_encodings(self):
        self.assertEqual(bf.encode_graph6(3, ((0, 1), (0, 2), (1, 2))), "Bw")
        self.assertEqual(bf.encode_graph6(4, ()), "C?")
        self.assertEqual(
            bf.encode_graph6(
                4, ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))),
            "C~",
        )
        self.assertEqual(bf.encode_graph6(5, ()), "D??")

    def test_roundtrip_is_edge_order_insensitive(self):
        edges = ((3, 4), (0, 2), (1, 3), (4, 0))
        text = bf.encode_graph6(5, edges)
        self.assertEqual(bf.decode_graph6(text),
                         (5, ((0, 2), (0, 4), (1, 3), (3, 4))))

    def test_encode_rejects_loop(self):
        with self.assertRaises(ValueError):
            bf.encode_graph6(4, ((1, 1),))

    def test_encode_rejects_out_of_range(self):
        with self.assertRaises(ValueError):
            bf.encode_graph6(4, ((0, 4),))

    def test_encode_rejects_large_n(self):
        with self.assertRaises(ValueError):
            bf.encode_graph6(63, ())


class ExpectedOutputTests(unittest.TestCase):
    def test_lines_match_cex_fast_check_format(self):
        out = bf.expected_output(["", ">comment", "C~", "DQc"])
        self.assertEqual(out, ["C~ 1", "DQc 1"])

    def test_n_filter_matches_cex_fast_n(self):
        out = bf.expected_output(["Bw", "C~"], expected_n=4)
        self.assertEqual(out, ["C~ 1"])

    def test_invalid_graph6_skipped_with_warning(self):
        stderr = io.StringIO()
        with redirect_stderr(stderr):
            out = bf.expected_output(["C", "C~"])
        self.assertEqual(out, ["C~ 1"])
        self.assertIn("skipping graph6", stderr.getvalue())

    def test_whitespace_is_stripped(self):
        self.assertEqual(bf.expected_output(["  C~  "]), ["C~ 1"])


class CompareTests(unittest.TestCase):
    def test_identical_outputs_match(self):
        lines = ["C~ 1", "DQc 1"]
        self.assertEqual(bf.compare_outputs(lines, lines), [])

    def test_blank_lines_are_ignored(self):
        self.assertEqual(
            bf.compare_outputs(["C~ 1", ""], ["", "C~ 1"]), [])

    def test_value_mismatch_reported(self):
        problems = bf.compare_outputs(["C~ 0"], ["C~ 1"])
        self.assertEqual(len(problems), 1)
        self.assertIn("C~", problems[0])
        self.assertIn("expected holds=1", problems[0])
        self.assertIn("got holds=0", problems[0])

    def test_missing_line_reported(self):
        problems = bf.compare_outputs(["C~ 1"], ["C~ 1", "DQc 1"])
        self.assertEqual(len(problems), 1)
        self.assertIn("missing from fast output", problems[0])
        self.assertIn("DQc 1", problems[0])

    def test_extra_line_reported(self):
        problems = bf.compare_outputs(["C~ 1", "DQc 1"], ["C~ 1"])
        self.assertEqual(len(problems), 1)
        self.assertIn("unexpected extra line", problems[0])

    def test_reordering_is_a_mismatch(self):
        problems = bf.compare_outputs(["DQc 1", "C~ 1"], ["C~ 1", "DQc 1"])
        self.assertEqual(len(problems), 2)

    def test_malformed_line_reported(self):
        problems = bf.compare_outputs(["garbage"], ["C~ 1"])
        self.assertEqual(len(problems), 1)
        self.assertIn("garbage", problems[0])

    def test_report_is_capped(self):
        fast = [f"C~ 1"] * 5
        expected = [f"C~ 0"] * 5
        problems = bf.compare_outputs(fast, expected, max_report=2)
        self.assertEqual(len(problems), 3)  # two reports + suppression note
        self.assertIn("suppressed", problems[-1])


class ParseSummaryTests(unittest.TestCase):
    def _lines(self, *entries):
        return [json.dumps(entry) for entry in entries]

    def test_aggregates_totals_and_rate(self):
        lines = self._lines(
            {"n": 10, "graphs": 100, "witnesses": 1, "elapsed_s": 2.0,
             "graphs_per_s": 50.0},
            {"n": 12, "graphs": 50, "witnesses": 0, "elapsed_s": 3.0,
             "graphs_per_s": 16.7},
        )
        summary = bf.parse_summary(lines)
        self.assertEqual(summary["shards"], 2)
        self.assertEqual(summary["graphs"], 150)
        self.assertEqual(summary["witnesses"], 1)
        self.assertEqual(summary["elapsed_s"], 5.0)
        self.assertEqual(summary["graphs_per_s"], 30.0)  # 150/5, not 66.7
        self.assertEqual(summary["duplicate_shards"], [])

    def test_duplicate_shard_warns(self):
        lines = self._lines(
            {"n": 10, "shard": 0, "graphs": 1, "witnesses": 0},
            {"n": 10, "shard": 0, "graphs": 2, "witnesses": 0},
        )
        stderr = io.StringIO()
        with redirect_stderr(stderr):
            summary = bf.parse_summary(lines)
        self.assertEqual(summary["duplicate_shards"], ["n=10,shard=0"])
        self.assertIn("duplicate shard id", stderr.getvalue())
        self.assertEqual(summary["graphs"], 3)

    def test_same_n_different_shards_is_not_duplicate(self):
        lines = self._lines(
            {"n": 10, "shard": 0, "graphs": 1, "witnesses": 0},
            {"n": 10, "shard": 1, "graphs": 2, "witnesses": 0},
        )
        stderr = io.StringIO()
        with redirect_stderr(stderr):
            summary = bf.parse_summary(lines)
        self.assertEqual(summary["duplicate_shards"], [])
        self.assertNotIn("duplicate", stderr.getvalue())

    def test_missing_shard_is_not_a_duplicate(self):
        # Raw cex_fast summaries carry only n; several shards share it.
        lines = self._lines(
            {"n": 10, "graphs": 1, "witnesses": 0},
            {"n": 10, "graphs": 2, "witnesses": 0},
        )
        stderr = io.StringIO()
        with redirect_stderr(stderr):
            summary = bf.parse_summary(lines)
        self.assertEqual(summary["duplicate_shards"], [])
        self.assertNotIn("duplicate", stderr.getvalue())
        self.assertEqual(summary["graphs"], 3)

    def test_missing_elapsed_gives_zero_rate(self):
        summary = bf.parse_summary(self._lines({"n": 4, "graphs": 7}))
        self.assertEqual(summary["witnesses"], 0)
        self.assertEqual(summary["graphs_per_s"], 0.0)

    def test_invalid_json_raises(self):
        with self.assertRaises(ValueError):
            bf.parse_summary(["{not json"])

    def test_non_json_timeout_note_skipped(self):
        stderr = io.StringIO()
        with redirect_stderr(stderr):
            summary = bf.parse_summary(
                ['{"n": 4, "graphs": 2}', "timeout after 900s"])
        self.assertEqual(summary["graphs"], 2)
        self.assertIn("ignoring non-JSON line", stderr.getvalue())

    def test_non_object_json_raises(self):
        with self.assertRaises(ValueError):
            bf.parse_summary(["[1, 2]"])

    def test_blank_lines_skipped(self):
        summary = bf.parse_summary(["", '{"n": 4, "graphs": 2}', ""])
        self.assertEqual(summary["shards"], 1)
        self.assertEqual(summary["graphs"], 2)


class SelfTestTests(unittest.TestCase):
    def test_self_test_passes(self):
        self.assertGreater(bf.self_test(), 0)


class MainTests(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.tmp = Path(self._tmp.name)

    def tearDown(self):
        self._tmp.cleanup()

    def _write(self, name, text):
        path = self.tmp / name
        path.write_text(text, encoding="utf-8")
        return path

    def test_self_test_mode(self):
        stdout = io.StringIO()
        with redirect_stdout(stdout):
            self.assertEqual(bf.main(["--self-test"]), 0)
        self.assertIn("self-test OK", stdout.getvalue())

    def test_graphs_mode(self):
        path = self._write("g.g6", ">header\nC~\nDQc\n")
        stdout = io.StringIO()
        with redirect_stdout(stdout):
            self.assertEqual(bf.main(["--graphs", str(path)]), 0)
        self.assertEqual(stdout.getvalue(), "C~ 1\nDQc 1\n")

    def test_graphs_mode_with_n(self):
        path = self._write("g.g6", "Bw\nC~\n")
        stdout = io.StringIO()
        with redirect_stdout(stdout):
            self.assertEqual(bf.main(["--graphs", str(path), "--n", "3"]), 0)
        self.assertEqual(stdout.getvalue(), "Bw 1\n")

    def test_compare_mode_match(self):
        fast = self._write("fast.txt", "C~ 1\nDQc 1\n")
        expected = self._write("expected.txt", "C~ 1\nDQc 1\n")
        stderr = io.StringIO()
        with redirect_stderr(stderr):
            self.assertEqual(
                bf.main(["--compare", str(fast), str(expected)]), 0)
        self.assertIn("outputs match", stderr.getvalue())

    def test_compare_mode_mismatch_exits_nonzero(self):
        fast = self._write("fast.txt", "C~ 0\n")
        expected = self._write("expected.txt", "C~ 1\n")
        stdout = io.StringIO()
        with redirect_stdout(stdout):
            self.assertEqual(
                bf.main(["--compare", str(fast), str(expected)]), 1)
        self.assertIn("holds=1", stdout.getvalue())

    def test_parse_summary_mode(self):
        path = self._write(
            "shards.jsonl",
            '{"n": 4, "graphs": 10, "witnesses": 0, "elapsed_s": 1.0}\n'
            '{"n": 6, "graphs": 20, "witnesses": 1, "elapsed_s": 3.0}\n',
        )
        stdout = io.StringIO()
        with redirect_stdout(stdout):
            self.assertEqual(bf.main(["--parse-summary", str(path)]), 0)
        summary = json.loads(stdout.getvalue())
        self.assertEqual(summary["graphs"], 30)
        self.assertEqual(summary["witnesses"], 1)
        self.assertEqual(summary["graphs_per_s"], 7.5)

    def test_missing_file_returns_2(self):
        stderr = io.StringIO()
        with redirect_stderr(stderr):
            self.assertEqual(
                bf.main(["--graphs", str(self.tmp / "nope.g6")]), 2)
        self.assertIn("error", stderr.getvalue())


if __name__ == "__main__":
    unittest.main(verbosity=2)
