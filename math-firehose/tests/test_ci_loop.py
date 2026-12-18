"""Offline unit tests for math-firehose/ci_loop.py."""

import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import ci_loop as cl


class SanitizeTests(unittest.TestCase):
    def test_paths_and_weird_chars(self):
        self.assertEqual(cl.sanitize_id("Erdos91.x"), "Erdos91.x")
        self.assertEqual(cl.sanitize_id("a/b\\c"), "a-b-c")
        self.assertEqual(cl.sanitize_id("../../etc/passwd"), "etc-passwd")

    def test_empty_rejected(self):
        with self.assertRaises(ValueError):
            cl.sanitize_id("///")


class StageBatchTests(unittest.TestCase):
    def test_copies_source_and_sidecar(self):
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp) / "src"
            src.mkdir()
            (src / "Foo.bar.lean").write_text("theorem x : True := trivial\n",
                                             encoding="utf-8")
            (src / "Foo.bar.lean.meta.json").write_text(
                json.dumps({"problem": "Foo.bar"}), encoding="utf-8")
            out = Path(tmp) / "batch"
            staged = cl.stage_batch(out, {"Foo.bar": src / "Foo.bar.lean"})
            self.assertEqual([p.name for p in staged], ["Foo.bar.lean"])
            self.assertTrue((out / "Foo.bar.lean.meta.json").is_file())

    def test_cap_enforced(self):
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp) / "src"
            src.mkdir()
            candidates = {}
            for i in range(3):
                path = src / f"c{i}.lean"
                path.write_text("theorem x : True := trivial\n", encoding="utf-8")
                candidates[f"c{i}"] = path
            with self.assertRaises(ValueError):
                cl.stage_batch(Path(tmp) / "batch", candidates, max_candidates=2)


class ArtifactTests(unittest.TestCase):
    def test_parse_nested_artifacts(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            shard = root / "firehose-lean-Foo.bar"
            shard.mkdir()
            (shard / "Foo.bar.result.json").write_text(
                json.dumps({"candidate_id": "Foo.bar", "status": "fail",
                            "exit_code": 1}), encoding="utf-8")
            (shard / "Foo.bar.diagnostics.json").write_text(
                json.dumps([{"line": 3, "error_type": "unknown_tactic"}]),
                encoding="utf-8")
            (shard / "Foo.bar.log").write_text("submission-1.lean:3:2: error: "
                                               "unknown tactic\n", encoding="utf-8")
            found = cl.parse_artifact_dir(root)
        self.assertEqual(set(found), {"Foo.bar"})
        self.assertEqual(found["Foo.bar"]["result"]["status"], "fail")
        self.assertEqual(found["Foo.bar"]["diagnostics"][0]["line"], 3)
        self.assertIn("unknown tactic", found["Foo.bar"]["log"])

    def test_missing_dir_is_empty(self):
        self.assertEqual(cl.parse_artifact_dir("no-such-dir"), {})


class RunLoopTests(unittest.TestCase):
    def _verify(self, passing_by_round):
        calls = []

        def verify(pending, round_no):
            calls.append((round_no, sorted(pending)))
            outcome = cl.RoundOutcome(round_no=round_no)
            passing = passing_by_round.get(round_no, set())
            for candidate_id in pending:
                if candidate_id in passing:
                    outcome.passed.append(candidate_id)
                else:
                    outcome.failed.append(candidate_id)
                    outcome.diagnostics[candidate_id] = [
                        {"error_type": "unknown_tactic", "message": "boom",
                         "goal_state": "⊢ P"}]
            return outcome

        return verify, calls

    def test_all_pass_first_round(self):
        verify, calls = self._verify({1: {"a", "b"}})
        result = cl.run_loop({"a": "x", "b": "y"}, verify,
                             fix=lambda *_: None, rounds=4)
        self.assertEqual(len(calls), 1)
        self.assertEqual(sorted(result.winners), ["a", "b"])
        self.assertEqual(result.unresolved, {})

    def test_fix_then_pass_second_round(self):
        verify, calls = self._verify({2: {"a"}})
        fixes = []

        def fix(candidate_id, diagnostics, round_no):
            fixes.append((candidate_id, round_no,
                          diagnostics[0]["error_type"]))
            return "fixed source"

        result = cl.run_loop({"a": "broken"}, verify, fix, rounds=4)
        self.assertEqual(len(calls), 2)
        self.assertEqual(fixes, [("a", 1, "unknown_tactic")])
        self.assertEqual(result.winners, {"a": "fixed source"})
        self.assertEqual(result.pass_rates(), [
            {"round": 1, "passed": 0, "failed": 1, "of": 1},
            {"round": 2, "passed": 1, "failed": 0, "of": 1},
        ])

    def test_noop_fix_does_not_burn_another_round(self):
        verify, calls = self._verify({})
        result = cl.run_loop({"a": "same"}, verify,
                             lambda *_: "same", rounds=4)
        self.assertEqual(len(calls), 1)
        self.assertIn("a", result.unresolved)

    def test_fixer_none_is_unresolved(self):
        verify, calls = self._verify({})
        result = cl.run_loop({"a": "x"}, verify, lambda *_: None, rounds=4)
        self.assertEqual(len(calls), 1)
        self.assertEqual(result.unresolved["a"][0]["error_type"],
                         "unknown_tactic")

    def test_round_cap_respected(self):
        verify, calls = self._verify({})

        def always_fix(candidate_id, diagnostics, round_no):
            return f"version {round_no}"

        result = cl.run_loop({"a": "v0"}, verify, always_fix, rounds=3)
        self.assertEqual(len(calls), 3)
        self.assertIn("a", result.unresolved)

    def test_to_dict_shape(self):
        verify, _ = self._verify({1: {"a"}})
        result = cl.run_loop({"a": "x"}, verify, lambda *_: None, rounds=2)
        payload = result.to_dict()
        self.assertEqual(payload["winners"], ["a"])
        self.assertEqual(payload["pass_rates"][0]["passed"], 1)


if __name__ == "__main__":
    unittest.main(verbosity=2)
