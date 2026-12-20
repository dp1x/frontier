"""Fully offline unit tests for math-firehose/lean/check_axioms.py.

Runnable via pytest or directly:
    python math-firehose/tests/test_check_axioms.py

Temp files are written under R:\\firehose\\gate-tests\\ (created here),
never under the system temp directory on C:.
"""

from __future__ import annotations

import importlib.util
import io
import shutil
import sys
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

CHECK_PATH = Path(__file__).resolve().parent.parent / "lean" / "check_axioms.py"
_spec = importlib.util.spec_from_file_location("firehose_check_axioms", CHECK_PATH)
assert _spec is not None and _spec.loader is not None
check_axioms = importlib.util.module_from_spec(_spec)
sys.modules[_spec.name] = check_axioms
_spec.loader.exec_module(check_axioms)

BASE = Path(r"R:\firehose\gate-tests")

GOOD = (
    "'OMA.solution' depends on axioms: "
    "[propext, Classical.choice, Quot.sound]\n"
)
NO_AXIOMS = "'OMA.solution' does not depend on any axioms\n"


class CheckTranscriptTests(unittest.TestCase):
    def problems(self, text: str, theorems: list[str] | None = None) -> list[str]:
        return check_axioms.check_transcript(text, theorems)

    def assertProblem(self, problems: list[str], needle: str) -> None:
        self.assertTrue(
            any(needle in problem for problem in problems),
            f"no problem containing {needle!r} in {problems!r}",
        )

    # -- passing transcripts ------------------------------------------------
    def test_allowed_axioms_only_passes(self):
        self.assertEqual([], self.problems(GOOD))

    def test_no_axioms_line_passes(self):
        self.assertEqual([], self.problems(NO_AXIOMS))

    def test_unrelated_lines_ignored(self):
        text = "info: building OMA\n" + GOOD + "some other output\n"
        self.assertEqual([], self.problems(text))

    def test_surrounding_whitespace_tolerated(self):
        self.assertEqual([], self.problems("   " + GOOD.strip() + "   \n"))

    def test_named_theorem_present_once_passes(self):
        self.assertEqual([], self.problems(GOOD, ["OMA.solution"]))

    def test_wrapped_axiom_list_is_one_report(self):
        # Lean wraps long reports across lines (long reduction namespaces).
        text = ("'OMA.R_Some_Very_Long_Namespace_R1_H1_R1.main' depends on axioms: "
                "[propext,\n Classical.choice,\n Quot.sound]\n")
        theorem = "OMA.R_Some_Very_Long_Namespace_R1_H1_R1.main"
        self.assertEqual([], self.problems(text, [theorem]))

    def test_wrapped_axiom_list_still_rejects_sorry(self):
        text = ("'OMA.R_Long_R1_H1_R1.main' depends on axioms: [propext,\n"
                " sorryAx,\n Quot.sound]\n")
        self.assertProblem(self.problems(text), "sorryAx")

    # -- forbidden axioms ---------------------------------------------------
    def test_sorry_ax_rejected(self):
        problems = self.problems("'OMA.solution' depends on axioms: [sorryAx]\n")
        self.assertProblem(problems, "sorryAx")

    def test_of_reduce_bool_rejected(self):
        problems = self.problems(
            "'OMA.solution' depends on axioms: [Lean.ofReduceBool]\n"
        )
        self.assertProblem(problems, "Lean.ofReduceBool")

    def test_trust_compiler_rejected(self):
        problems = self.problems(
            "'OMA.solution' depends on axioms: [Lean.trustCompiler]\n"
        )
        self.assertProblem(problems, "Lean.trustCompiler")

    def test_forbidden_token_outside_report_line_rejected(self):
        problems = self.problems("-- audit skipped: sorryAx\n")
        self.assertProblem(problems, "forbidden token sorryAx")

    # -- allowlist ----------------------------------------------------------
    def test_axiom_outside_allowlist_rejected(self):
        problems = self.problems(
            "'OMA.solution' depends on axioms: [propext, My.axiom]\n"
        )
        self.assertProblem(problems, "outside the allowed set")
        self.assertProblem(problems, "My.axiom")

    def test_allowed_axiom_not_reported_as_outside(self):
        problems = self.problems("'OMA.solution' depends on axioms: [propext]\n")
        self.assertEqual([], problems)

    # -- named theorems -----------------------------------------------------
    def test_missing_named_theorem_rejected(self):
        problems = self.problems(GOOD, ["OMA.solution", "OMA.other"])
        self.assertProblem(
            problems, "OMA.other: expected exactly one axiom report line, found 0"
        )

    def test_duplicate_report_line_rejected(self):
        problems = self.problems(GOOD + GOOD, ["OMA.solution"])
        self.assertProblem(
            problems, "OMA.solution: expected exactly one axiom report line, found 2"
        )

    def test_silent_transcript_rejected_for_named_theorem(self):
        problems = self.problems("", ["OMA.solution"])
        self.assertProblem(problems, "found 0")

    # -- empty transcripts --------------------------------------------------
    def test_empty_transcript_rejected(self):
        problems = self.problems("")
        self.assertProblem(problems, "no axiom lines found in transcript")

    def test_whitespace_only_transcript_rejected(self):
        problems = self.problems("\n   \n\t\n")
        self.assertProblem(problems, "no axiom lines found in transcript")


class CliTests(unittest.TestCase):
    def setUp(self):
        BASE.mkdir(parents=True, exist_ok=True)
        self.dir = BASE / f"check-axioms-{self._testMethodName}"
        shutil.rmtree(self.dir, ignore_errors=True)
        self.dir.mkdir(parents=True)

    def tearDown(self):
        shutil.rmtree(self.dir, ignore_errors=True)

    def write(self, name: str, text: str) -> Path:
        path = self.dir / name
        path.write_text(text, encoding="utf-8")
        return path

    def run_cli(self, *args: str) -> tuple[int, str, str]:
        stdout, stderr = io.StringIO(), io.StringIO()
        with redirect_stdout(stdout), redirect_stderr(stderr):
            code = check_axioms.main(list(args))
        return code, stdout.getvalue(), stderr.getvalue()

    def test_no_args_exit2(self):
        code, _, stderr = self.run_cli()
        self.assertEqual(2, code)
        self.assertIn("check_axioms.py TRANSCRIPT", stderr)

    def test_missing_transcript_file_exit2(self):
        code, _, stderr = self.run_cli(str(self.dir / "does-not-exist.txt"))
        self.assertEqual(2, code)
        self.assertIn("check_axioms:", stderr)

    def test_allowed_transcript_exit0(self):
        path = self.write("ok.txt", GOOD)
        code, stdout, _ = self.run_cli(str(path))
        self.assertEqual(0, code)
        self.assertIn("ok: axioms within", stdout)

    def test_forbidden_axiom_exit1(self):
        path = self.write("bad.txt", "'OMA.solution' depends on axioms: [sorryAx]\n")
        code, _, stderr = self.run_cli(str(path))
        self.assertEqual(1, code)
        self.assertIn("FAIL:", stderr)

    def test_empty_transcript_exit1(self):
        path = self.write("empty.txt", "")
        code, _, stderr = self.run_cli(str(path))
        self.assertEqual(1, code)
        self.assertIn("no axiom lines found", stderr)

    def test_named_theorem_present_exit0(self):
        path = self.write("ok.txt", GOOD)
        code, _, _ = self.run_cli(str(path), "OMA.solution")
        self.assertEqual(0, code)

    def test_named_theorem_missing_exit1(self):
        path = self.write("ok.txt", GOOD)
        code, _, stderr = self.run_cli(str(path), "OMA.other")
        self.assertEqual(1, code)
        self.assertIn("OMA.other", stderr)


if __name__ == "__main__":
    unittest.main(verbosity=2)
