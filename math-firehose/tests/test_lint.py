"""Tests for math-firehose/lint.py.

Runnable via pytest or directly:
    python math-firehose/tests/test_lint.py

Temp files are written under R:\\firehose\\lint-tests\\ (created here),
never under the system temp directory on C:.
"""

from __future__ import annotations

import importlib.util
import shutil
import sys
import unittest
from pathlib import Path

LINT_PATH = Path(__file__).resolve().parent.parent / "lint.py"
_spec = importlib.util.spec_from_file_location("firehose_lint", LINT_PATH)
assert _spec is not None and _spec.loader is not None
lint = importlib.util.module_from_spec(_spec)
sys.modules[_spec.name] = lint  # dataclasses look the module up by name
_spec.loader.exec_module(lint)

BASE = Path(r"R:\firehose\lint-tests")


def tokens(text: str) -> list[str]:
    return [violation.token for violation in lint.lint_text(text)]


class LintTextTests(unittest.TestCase):
    def test_sorry_fails(self):
        self.assertIn("sorry", tokens("theorem bad : True := by sorry\n"))

    def test_axiom_fails(self):
        self.assertIn("axiom", tokens("axiom bad_ax : True\n"))

    def test_native_decide_fails(self):
        self.assertIn(
            "native_decide", tokens("theorem bad : True := by native_decide\n")
        )

    def test_double_quote_fails(self):
        self.assertIn("double-quote", tokens('def bad : String := "x"\n'))

    def test_clean_solution_passes(self):
        text = "theorem OMA.solution : type_of% @foo := by exact trivial\n"
        self.assertEqual([], tokens(text))

    def test_sorry_in_line_comment_passes(self):
        self.assertEqual([], tokens("-- sorry in comment\n"))

    def test_sorry_free_lemma_identifier_passes(self):
        text = "theorem sorry_free_lemma : True := trivial\n"
        self.assertEqual([], tokens(text))

    def test_decide_true_fails(self):
        self.assertIn("decide := true", tokens("theorem bad : decide := true\n"))

    def test_sorry_in_block_comment_passes(self):
        text = "/- sorry\nstill a comment -/\ntheorem ok : True := trivial\n"
        self.assertEqual([], tokens(text))

    # Upstream-synced rules (tools/lint.py of lefttosolve2/open-math-agents).
    def test_macro_prefix_fails(self):
        self.assertIn("macro_rules", tokens("macro_rules bad | _ => `(True)\n"))

    def test_hash_eval_command_fails(self):
        self.assertIn("#eval", tokens("#eval 1 + 1\n"))

    def test_attribute_other_than_simp_fails(self):
        self.assertIn("@[category test]", tokens("@[category test] theorem t : True := trivial\n"))

    def test_simp_attribute_passes(self):
        self.assertEqual([], tokens("@[simp] theorem t : True := trivial\n"))

    def test_set_option_without_in_fails(self):
        violations = tokens("set_option maxHeartbeats 400000\n")
        self.assertTrue(any(t.startswith("set_option") for t in violations))

    def test_numeric_set_option_with_in_passes(self):
        self.assertEqual([], tokens("set_option maxHeartbeats 400000 in\ntheorem t : True := trivial\n"))

    def test_import_lean_fails(self):
        self.assertIn("Lean import", tokens("import Lean\n"))

    def test_meta_token_fails(self):
        self.assertIn("meta", tokens("meta def bad : Nat := 1\n"))

    def test_repr_name_instance_fails(self):
        violations = tokens("instance : Repr Name := ⟨fun _ => .nil⟩\n")
        self.assertTrue(any(t.startswith("Repr") for t in violations))


class LintFileTests(unittest.TestCase):
    def setUp(self):
        self.dir = BASE / self._testMethodName
        self.dir.mkdir(parents=True, exist_ok=True)

    def tearDown(self):
        shutil.rmtree(self.dir, ignore_errors=True)

    def write_sample(self, name: str, text: str) -> Path:
        path = self.dir / name
        path.write_text(text, encoding="utf-8")
        return path

    def test_lint_file_clean_passes(self):
        path = self.write_sample(
            "clean.lean",
            "theorem OMA.solution : type_of% @foo := by exact trivial\n",
        )
        self.assertEqual([], lint.lint_file(path))

    def test_lint_file_poisoned_fails(self):
        path = self.write_sample(
            "poisoned.lean", "theorem bad : True := by sorry\n"
        )
        violations = lint.lint_file(path)
        self.assertEqual(1, len(violations))
        self.assertEqual(str(path), violations[0].path)
        self.assertEqual(1, violations[0].line)
        self.assertEqual("sorry", violations[0].token)


if __name__ == "__main__":
    unittest.main()
