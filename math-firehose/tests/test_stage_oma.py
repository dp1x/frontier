"""Fully offline unit tests for math-firehose/stage_oma.py.

Runnable via pytest or directly:
    python math-firehose/tests/test_stage_oma.py

Temp trees are written under R:\\firehose\\gate-tests\\ (created here),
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

STAGE_PATH = Path(__file__).resolve().parent.parent / "stage_oma.py"
_spec = importlib.util.spec_from_file_location("firehose_stage_oma", STAGE_PATH)
assert _spec is not None and _spec.loader is not None
stage_oma = importlib.util.module_from_spec(_spec)
sys.modules[_spec.name] = stage_oma
_spec.loader.exec_module(stage_oma)

BASE = Path(r"R:\firehose\gate-tests")


class SanTests(unittest.TestCase):
    def test_dot_and_dash_become_underscores(self):
        self.assertEqual("mo_301039_R1", stage_oma.san("mo-301039.R1"))

    def test_example_from_docstring(self):
        # lean/oma/reductions/mo-301039.R1.lean -> OMAReductions/R_<san>.lean
        self.assertEqual(
            "R_mo_301039_R1.lean",
            f"R_{stage_oma.san('mo-301039.R1')}.lean",
        )

    def test_alphanumeric_kept(self):
        self.assertEqual("Erdos64R1", stage_oma.san("Erdos64R1"))

    def test_other_characters_mapped(self):
        self.assertEqual("a_b_c_d", stage_oma.san("a b/c-d"))

    def test_empty_name(self):
        self.assertEqual("", stage_oma.san(""))


class StageTests(unittest.TestCase):
    def setUp(self):
        BASE.mkdir(parents=True, exist_ok=True)
        self.root = BASE / f"stage-{self._testMethodName}"
        shutil.rmtree(self.root, ignore_errors=True)
        self.lean = self.root / "lean"
        self.lean.mkdir(parents=True)

    def tearDown(self):
        shutil.rmtree(self.root, ignore_errors=True)

    def source(self, subdir: str, name: str, text: str = "-- source\n") -> Path:
        path = self.lean / "oma" / subdir / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
        return path

    def test_copies_statements_and_reductions(self):
        self.source("statements", "mo-301039.lean", "theorem s : True := trivial\n")
        self.source("reductions", "mo-301039.R1.lean", "theorem r : True := trivial\n")
        staged = stage_oma.stage(self.lean)
        self.assertEqual(
            {
                "OMAStatements": ["S_mo_301039.lean"],
                "OMAReductions": ["R_mo_301039_R1.lean"],
            },
            staged,
        )
        self.assertEqual(
            "theorem s : True := trivial\n",
            (self.lean / "OMAStatements" / "S_mo_301039.lean").read_text(
                encoding="utf-8"
            ),
        )
        self.assertEqual(
            "theorem r : True := trivial\n",
            (self.lean / "OMAReductions" / "R_mo_301039_R1.lean").read_text(
                encoding="utf-8"
            ),
        )

    def test_modules_staged_in_sorted_order(self):
        for name in ("b.lean", "a.lean", "c.lean"):
            self.source("statements", name)
        self.assertEqual(
            ["S_a.lean", "S_b.lean", "S_c.lean"],
            stage_oma.stage(self.lean)["OMAStatements"],
        )

    def test_non_lean_files_ignored(self):
        self.source("statements", "README.md")
        self.source("statements", "ok.lean")
        self.assertEqual(
            ["S_ok.lean"], stage_oma.stage(self.lean)["OMAStatements"]
        )

    def test_stale_outputs_removed(self):
        stale = self.lean / "OMAStatements" / "S_stale.lean"
        stale.parent.mkdir(parents=True)
        stale.write_text("stale\n", encoding="utf-8")
        nested = self.lean / "OMAReductions" / "old" / "x.lean"
        nested.parent.mkdir(parents=True)
        nested.write_text("", encoding="utf-8")
        self.source("statements", "keep.lean")
        staged = stage_oma.stage(self.lean)
        self.assertEqual(["S_keep.lean"], staged["OMAStatements"])
        self.assertEqual(
            ["S_keep.lean"],
            sorted(p.name for p in (self.lean / "OMAStatements").iterdir()),
        )
        self.assertEqual([], list((self.lean / "OMAReductions").iterdir()))

    def test_repeated_stage_is_idempotent(self):
        self.source("reductions", "x.R1.lean", "one\n")
        first = stage_oma.stage(self.lean)
        (self.lean / "OMAReductions" / "R_x_R1.lean").write_text(
            "changed\n", encoding="utf-8"
        )
        second = stage_oma.stage(self.lean)
        self.assertEqual(first, second)
        self.assertEqual(
            "one\n",
            (self.lean / "OMAReductions" / "R_x_R1.lean").read_text(
                encoding="utf-8"
            ),
        )

    def test_empty_source_directory_stages_empty_library(self):
        (self.lean / "oma" / "statements").mkdir(parents=True)
        staged = stage_oma.stage(self.lean)
        self.assertEqual([], staged["OMAStatements"])
        self.assertTrue((self.lean / "OMAStatements").is_dir())
        self.assertEqual([], list((self.lean / "OMAStatements").iterdir()))

    def test_missing_source_directories_is_fine(self):
        staged = stage_oma.stage(self.lean)
        self.assertEqual(
            {"OMAStatements": [], "OMAReductions": []}, staged
        )
        self.assertTrue((self.lean / "OMAStatements").is_dir())
        self.assertTrue((self.lean / "OMAReductions").is_dir())

    def test_target_file_instead_of_directory_raises_os_error(self):
        (self.lean / "OMAStatements").write_text("not a dir", encoding="utf-8")
        with self.assertRaises(OSError):
            stage_oma.stage(self.lean)


class CliTests(unittest.TestCase):
    def setUp(self):
        BASE.mkdir(parents=True, exist_ok=True)
        self.root = BASE / f"stage-cli-{self._testMethodName}"
        shutil.rmtree(self.root, ignore_errors=True)
        self.lean = self.root / "lean"
        self.lean.mkdir(parents=True)

    def tearDown(self):
        shutil.rmtree(self.root, ignore_errors=True)

    def run_cli(self, *args: str) -> tuple[int, str, str]:
        stdout, stderr = io.StringIO(), io.StringIO()
        with redirect_stdout(stdout), redirect_stderr(stderr):
            code = stage_oma.main(list(args))
        return code, stdout.getvalue(), stderr.getvalue()

    def test_cli_lists_staged_modules_exit0(self):
        path = self.lean / "oma" / "statements" / "s-1.lean"
        path.parent.mkdir(parents=True)
        path.write_text("-- s\n", encoding="utf-8")
        code, stdout, _ = self.run_cli("--lean-dir", str(self.lean))
        self.assertEqual(0, code)
        self.assertIn("OMAStatements: 1 module(s) staged", stdout)
        self.assertIn("  S_s_1.lean", stdout)
        self.assertIn("OMAReductions: 0 module(s) staged", stdout)

    def test_cli_missing_source_tree_exit0(self):
        code, stdout, _ = self.run_cli("--lean-dir", str(self.lean))
        self.assertEqual(0, code)
        self.assertIn("OMAStatements: 0 module(s) staged", stdout)

    def test_cli_stage_failure_exit1(self):
        (self.lean / "OMAStatements").write_text("not a dir", encoding="utf-8")
        code, _, stderr = self.run_cli("--lean-dir", str(self.lean))
        self.assertEqual(1, code)
        self.assertIn("stage_oma:", stderr)


if __name__ == "__main__":
    unittest.main(verbosity=2)
