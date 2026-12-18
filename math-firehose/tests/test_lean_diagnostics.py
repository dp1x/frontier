"""Offline unit tests for math-firehose/lean_diagnostics.py."""

import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stderr
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import lean_diagnostics as ld


TRANSCRIPT = """\
staged OMAStatements: (empty)
submission-1.lean:10:2: error: unknown tactic
⊢ Nat.Prime 4
submission-1.lean:12:8: error(lean.unknownIdentifier): unknown identifier 'Finset.card_piar'
⊢ {a, b}.card = 2
submission-1.lean:20:4: error: unsolved goals
case h
a b : Nat
ha : a = 2
⊢ a + b = 4
submission-1.lean:25:0: warning: declaration uses 'sorry'
'OMA.solution' depends on axioms: [propext, sorryAx]
"""


class ParseTests(unittest.TestCase):
    def test_three_errors_one_warning(self):
        diagnostics = ld.parse_lean_output(TRANSCRIPT)
        self.assertEqual(len(diagnostics), 4)
        self.assertEqual([d["severity"] for d in diagnostics],
                         ["error", "error", "error", "warning"])

    def test_first_error_classified_with_goal(self):
        first = ld.parse_lean_output(TRANSCRIPT)[0]
        self.assertEqual(first["file"], "submission-1.lean")
        self.assertEqual((first["line"], first["col"]), (10, 2))
        self.assertEqual(first["error_type"], "unknown_tactic")
        self.assertEqual(first["goal_state"], "⊢ Nat.Prime 4")

    def test_lean_error_code_wins(self):
        second = ld.parse_lean_output(TRANSCRIPT)[1]
        self.assertEqual(second["error_type"], "lean.unknownIdentifier")

    def test_multiline_goal_state_kept(self):
        third = ld.parse_lean_output(TRANSCRIPT)[2]
        self.assertIn("a b : Nat", third["goal_state"])
        self.assertIn("⊢ a + b = 4", third["goal_state"])

    def test_no_goal_gives_empty_string(self):
        warning = ld.parse_lean_output(TRANSCRIPT)[3]
        self.assertEqual(warning["goal_state"], "")

    def test_classify_fallbacks(self):
        self.assertEqual(ld.classify("type mismatch, expected X got Y"),
                         "type_mismatch")
        self.assertEqual(ld.classify("failed to synthesize instance"),
                         "instance_synthesis")
        self.assertEqual(ld.classify("something else"), "other")

    def test_empty_and_noise(self):
        self.assertEqual(ld.parse_lean_output(""), [])
        self.assertEqual(ld.parse_lean_output("all candidates passed"), [])

    def test_cli_writes_json_with_candidate_id(self):
        with tempfile.TemporaryDirectory() as tmp:
            log = Path(tmp) / "x.log"
            log.write_text(TRANSCRIPT, encoding="utf-8")
            out = Path(tmp) / "x.diagnostics.json"
            with redirect_stderr(io.StringIO()):
                code = ld.main([str(log), "--json-out", str(out),
                                "--candidate-id", "OeisA158110.a_0"])
            self.assertEqual(code, 0)
            data = json.loads(out.read_text(encoding="utf-8"))
            self.assertEqual({d["candidate_id"] for d in data},
                             {"OeisA158110.a_0"})

    def test_cli_missing_file(self):
        with redirect_stderr(io.StringIO()):
            self.assertEqual(ld.main(["no-such.log"]), 2)


if __name__ == "__main__":
    unittest.main(verbosity=2)
