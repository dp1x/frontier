"""Offline unit tests for math-firehose/lean/verify_candidate.py.

Only the pure-Python parts are tested (no Lean, no lake, no network):
header_imports, infer_meta, load_meta (with a sidecar), guard_command,
compose and audit (with fabricated transcripts).

Runnable via pytest or directly:
    python math-firehose/tests/test_verify_candidate.py

Temp files are written under R:\\firehose\\runner-qa\\ (created here),
never under the system temp directory on C:.
"""

from __future__ import annotations

import importlib.util
import json
import shutil
import sys
import unittest
from pathlib import Path

VERIFY_PATH = (
    Path(__file__).resolve().parent.parent / "lean" / "verify_candidate.py"
)
_spec = importlib.util.spec_from_file_location(
    "verify_candidate_under_test", VERIFY_PATH
)
assert _spec is not None and _spec.loader is not None
verify_candidate = importlib.util.module_from_spec(_spec)
sys.modules[_spec.name] = verify_candidate  # dataclasses look the module up by name
_spec.loader.exec_module(verify_candidate)

Meta = verify_candidate.Meta

BASE = Path(r"R:\firehose\runner-qa")
NONCE = "OMA_AUDIT_0123456789abcdef"

PROOF = """import FormalConjectures.Wikipedia.BusyBeaver

-- Problem: Busy Beaver - BB 1
-- Credit: @dp1x
theorem OMA.solution : type_of% @BusyBeaver.BB_1 := by
  decide
"""

REDUCTION = """import OMAReductions.R_demo_R1

namespace OMA.R_demo.R1

def H1 : Prop := True
def H2 : Prop := True

theorem main : OMA.R_demo_R1.H1 -> OMA.R_demo_R1.H2 := by
  intro h
  exact h

end OMA.R_demo.R1
"""


class HeaderImportsTests(unittest.TestCase):
    def test_collects_header_imports(self):
        text = "import Mathlib\nimport OMAStatements.S_demo\n\ntheorem t : True := trivial\n"
        self.assertEqual(
            ["Mathlib", "OMAStatements.S_demo"],
            verify_candidate.header_imports(text),
        )

    def test_stops_at_first_non_import_line(self):
        text = "import A\ntheorem t : True := trivial\nimport B\n"
        self.assertEqual(["A"], verify_candidate.header_imports(text))

    def test_comments_and_blank_lines_are_skipped(self):
        text = "import A\n-- note\n\nimport B\n"
        self.assertEqual(["A", "B"], verify_candidate.header_imports(text))

    def test_comment_before_imports(self):
        self.assertEqual(
            ["A"], verify_candidate.header_imports("-- header\nimport A\n")
        )

    def test_single_line_block_comment_skipped(self):
        self.assertEqual(
            ["A"], verify_candidate.header_imports("/- header -/\nimport A\n")
        )

    def test_multiline_block_comment_skipped(self):
        text = "/-\nimport Hidden\n-/\nimport A\n"
        self.assertEqual(["A"], verify_candidate.header_imports(text))

    def test_import_inside_block_comment_ignored(self):
        text = "/-\nimport Hidden\n-/\ntheorem t : True := trivial\n"
        self.assertEqual([], verify_candidate.header_imports(text))

    def test_no_imports(self):
        self.assertEqual(
            [], verify_candidate.header_imports("theorem t : True := trivial\n")
        )


class InferMetaTests(unittest.TestCase):
    def test_proof_infers_type_of_target(self):
        meta = verify_candidate.infer_meta(PROOF)
        self.assertEqual("proof", meta.kind)
        self.assertEqual("OMA.solution", meta.theorem)
        self.assertEqual("type_of% @BusyBeaver.BB_1", meta.target)
        self.assertEqual([], meta.hypotheses)

    def test_step_infers_proposition_target(self):
        text = (
            "import OMAReductions.R_demo_R1\n\n"
            "theorem OMA.solution : OMA.R_demo_R1.H1 := by\n  trivial\n"
        )
        meta = verify_candidate.infer_meta(text)
        self.assertEqual("proof", meta.kind)
        self.assertEqual("OMA.solution", meta.theorem)
        self.assertEqual("OMA.R_demo_R1.H1", meta.target)

    def test_disproof_inferred(self):
        text = (
            "import OMAStatements.S_demo\n\n"
            "theorem OMA.disproof : ¬ (type_of% @demo) := by\n  intro h\n  exact h\n"
        )
        meta = verify_candidate.infer_meta(text)
        self.assertEqual("disproof", meta.kind)
        self.assertEqual("OMA.disproof", meta.theorem)
        self.assertEqual("type_of% @demo", meta.target)

    def test_reduction_inferred_with_hypotheses_in_order(self):
        meta = verify_candidate.infer_meta(REDUCTION)
        self.assertEqual("reduction", meta.kind)
        self.assertEqual("OMA.R_demo.R1.main", meta.theorem)
        self.assertEqual(
            ["OMA.R_demo.R1.H1", "OMA.R_demo.R1.H2"], meta.hypotheses
        )

    def test_namespace_without_main_is_not_a_reduction(self):
        text = "namespace OMA.R_demo.R1\n\ntheorem foo : True := trivial\n"
        meta = verify_candidate.infer_meta(text)
        self.assertEqual("proof", meta.kind)
        self.assertEqual("OMA.solution", meta.theorem)

    def test_plain_namespace_is_not_a_reduction(self):
        text = "namespace Foo\n\ntheorem main : True := trivial\n"
        self.assertEqual("proof", verify_candidate.infer_meta(text).kind)

    def test_first_oma_theorem_wins(self):
        text = "theorem OMA.first : True := trivial\ntheorem OMA.second : True := trivial\n"
        self.assertEqual("OMA.first", verify_candidate.infer_meta(text).theorem)

    def test_non_oma_theorem_ignored(self):
        meta = verify_candidate.infer_meta("theorem helper : True := trivial\n")
        self.assertEqual("OMA.solution", meta.theorem)
        self.assertEqual("", meta.target)

    def test_no_target_when_nothing_typed(self):
        self.assertEqual("", verify_candidate.infer_meta("def x := 1\n").target)


class LoadMetaTests(unittest.TestCase):
    def setUp(self):
        self.dir = BASE / self._testMethodName
        self.dir.mkdir(parents=True, exist_ok=True)
        self.path = self.dir / "demo.lean"
        self.path.write_text(PROOF, encoding="utf-8")

    def tearDown(self):
        shutil.rmtree(self.dir, ignore_errors=True)

    def write_sidecar(self, data) -> None:
        sidecar = self.dir / "demo.lean.meta.json"
        sidecar.write_text(json.dumps(data), encoding="utf-8")

    def test_no_sidecar_is_inferred(self):
        meta, source = verify_candidate.load_meta(self.path, PROOF)
        self.assertEqual("inferred", source)
        self.assertEqual("type_of% @BusyBeaver.BB_1", meta.target)

    def test_sidecar_overrides_every_field(self):
        self.write_sidecar(
            {
                "problem": "busy-beaver-1",
                "kind": "disproof",
                "theorem": "OMA.disproof",
                "target": "@BusyBeaver.BB_1",
                "hypotheses": ["OMA.H1"],
            }
        )
        meta, source = verify_candidate.load_meta(self.path, PROOF)
        self.assertEqual("sidecar", source)
        self.assertEqual("busy-beaver-1", meta.problem)
        self.assertEqual("disproof", meta.kind)
        self.assertEqual("OMA.disproof", meta.theorem)
        self.assertEqual("@BusyBeaver.BB_1", meta.target)
        self.assertEqual(["OMA.H1"], meta.hypotheses)

    def test_sidecar_missing_target_falls_back_to_inferred(self):
        self.write_sidecar({"kind": "proof"})
        meta, source = verify_candidate.load_meta(self.path, PROOF)
        self.assertEqual("sidecar", source)
        self.assertEqual("type_of% @BusyBeaver.BB_1", meta.target)
        self.assertEqual("OMA.solution", meta.theorem)

    def test_sidecar_empty_theorem_falls_back_to_inferred(self):
        self.write_sidecar({"theorem": ""})
        meta, _ = verify_candidate.load_meta(self.path, PROOF)
        self.assertEqual("OMA.solution", meta.theorem)

    def test_sidecar_unknown_keys_ignored(self):
        self.write_sidecar({"target": "@X", "mystery": 1})
        meta, _ = verify_candidate.load_meta(self.path, PROOF)
        self.assertEqual("@X", meta.target)

    def test_sidecar_bad_kind_raises(self):
        self.write_sidecar({"kind": "lemma"})
        with self.assertRaises(ValueError):
            verify_candidate.load_meta(self.path, PROOF)

    def test_sidecar_non_object_raises(self):
        self.write_sidecar(["proof"])
        with self.assertRaises(ValueError):
            verify_candidate.load_meta(self.path, PROOF)

    def test_sidecar_invalid_json_raises(self):
        (self.dir / "demo.lean.meta.json").write_text("{not json", encoding="utf-8")
        with self.assertRaises(json.JSONDecodeError):
            verify_candidate.load_meta(self.path, PROOF)


class GuardCommandTests(unittest.TestCase):
    def test_type_of_prefix_becomes_at_target(self):
        meta = Meta(target="type_of% @BusyBeaver.BB_1")
        self.assertEqual(
            "#oma_guard proof OMA.solution @BusyBeaver.BB_1",
            verify_candidate.guard_command(meta),
        )

    def test_type_of_prefix_with_spaces(self):
        meta = Meta(target="type_of% @ BusyBeaver.BB_1")
        self.assertEqual(
            "#oma_guard proof OMA.solution @BusyBeaver.BB_1",
            verify_candidate.guard_command(meta),
        )

    def test_at_target_unchanged(self):
        meta = Meta(target="@BusyBeaver.BB_1")
        self.assertEqual(
            "#oma_guard proof OMA.solution @BusyBeaver.BB_1",
            verify_candidate.guard_command(meta),
        )

    def test_step_target_unchanged(self):
        meta = Meta(target="OMA.R_demo_R1.H1")
        self.assertEqual(
            "#oma_guard proof OMA.solution OMA.R_demo_R1.H1",
            verify_candidate.guard_command(meta),
        )

    def test_kind_theorem_and_hypotheses_included(self):
        meta = Meta(
            kind="reduction",
            theorem="OMA.R_demo.R1.main",
            target="OMA.R_demo.R1.H2",
            hypotheses=["OMA.R_demo.R1.H1"],
        )
        self.assertEqual(
            "#oma_guard reduction OMA.R_demo.R1.main OMA.R_demo.R1.H2 OMA.R_demo.R1.H1",
            verify_candidate.guard_command(meta),
        )

    def test_disproof_kind(self):
        meta = Meta(kind="disproof", theorem="OMA.disproof", target="@X")
        self.assertEqual(
            "#oma_guard disproof OMA.disproof @X",
            verify_candidate.guard_command(meta),
        )

    def test_empty_target_raises(self):
        with self.assertRaises(ValueError):
            verify_candidate.guard_command(Meta())


class ComposeTests(unittest.TestCase):
    META = Meta(kind="proof", theorem="OMA.solution", target="type_of% @demo")

    def guard_lines(self) -> list[str]:
        return verify_candidate.guard_source().splitlines()

    def test_guard_source_after_imports_and_command_at_end(self):
        text = (
            "import Mathlib\nimport OMAStatements.S_demo\n\n"
            "-- Problem: demo\ntheorem OMA.solution : type_of% @demo := by\n  trivial\n"
        )
        out = verify_candidate.compose(text, self.META, NONCE)
        lines = out.splitlines()
        guard = self.guard_lines()
        self.assertEqual(
            ["import Mathlib", "import OMAStatements.S_demo"], lines[:2]
        )
        self.assertEqual(guard, lines[2 : 2 + len(guard)])
        self.assertEqual(
            [
                "",
                "-- Problem: demo",
                "theorem OMA.solution : type_of% @demo := by",
                "  trivial",
                "",
                "#oma_guard proof OMA.solution @demo",
                f'#print "{NONCE}"',
                "#print axioms _root_.OMA.solution",
            ],
            lines[2 + len(guard) :],
        )
        self.assertTrue(out.endswith("\n"))

    def test_insertion_after_last_header_import(self):
        text = "import A\n-- between\nimport B\ntheorem t : True := trivial\n"
        lines = verify_candidate.compose(text, self.META, NONCE).splitlines()
        self.assertEqual(["import A", "-- between", "import B"], lines[:3])
        self.assertEqual(self.guard_lines()[0], lines[3])

    def test_insertion_stops_at_first_gap(self):
        text = "import A\ntheorem t : True := trivial\nimport B\n"
        lines = verify_candidate.compose(text, self.META, NONCE).splitlines()
        self.assertEqual("import A", lines[0])
        self.assertEqual(self.guard_lines()[0], lines[1])
        self.assertIn("import B", lines)

    def test_no_imports_inserts_at_start(self):
        text = "theorem OMA.solution : True := by trivial\n"
        lines = verify_candidate.compose(text, self.META, NONCE).splitlines()
        self.assertEqual(self.guard_lines()[0], lines[0])
        self.assertEqual(
            "#oma_guard proof OMA.solution @demo",
            lines[len(self.guard_lines()) + 2],
        )

    def test_audit_tail_appended(self):
        lines = verify_candidate.compose(
            "import A\n", self.META, NONCE
        ).splitlines()
        self.assertEqual(
            [
                "",
                "#oma_guard proof OMA.solution @demo",
                f'#print "{NONCE}"',
                "#print axioms _root_.OMA.solution",
            ],
            lines[-4:],
        )


class AuditTests(unittest.TestCase):
    META = Meta(kind="proof", theorem="OMA.solution", target="@X")

    def transcript(self, *lines: str) -> str:
        return "\n".join(lines) + "\n"

    def clean(self) -> str:
        return self.transcript(
            "OMA guard: ok",
            NONCE,
            "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]",
        )

    def test_clean_transcript_accepted(self):
        self.assertEqual([], verify_candidate.audit(self.clean(), self.META, NONCE))

    def test_no_axioms_report_accepted(self):
        text = self.transcript(
            "OMA guard: ok", NONCE, "'OMA.solution' does not depend on any axioms"
        )
        self.assertEqual([], verify_candidate.audit(text, self.META, NONCE))

    def test_missing_nonce_rejected(self):
        text = self.transcript(
            "OMA guard: ok",
            "'OMA.solution' depends on axioms: [propext]",
        )
        problems = verify_candidate.audit(text, self.META, NONCE)
        self.assertEqual(1, len(problems))
        self.assertIn("nonce", problems[0])

    def test_missing_guard_ok_rejected(self):
        text = self.transcript(
            NONCE,
            "'OMA.solution' depends on axioms: [propext]",
        )
        problems = verify_candidate.audit(text, self.META, NONCE)
        self.assertTrue(any("OMA guard: ok" in p for p in problems))

    def test_guard_ok_after_nonce_not_counted(self):
        text = self.transcript(
            NONCE,
            "OMA guard: ok",
            "'OMA.solution' depends on axioms: [propext]",
        )
        problems = verify_candidate.audit(text, self.META, NONCE)
        self.assertTrue(any("OMA guard: ok" in p for p in problems))

    def test_sorry_ax_rejected(self):
        text = self.transcript(
            "OMA guard: ok",
            NONCE,
            "'OMA.solution' depends on axioms: [sorryAx]",
        )
        problems = verify_candidate.audit(text, self.META, NONCE)
        self.assertTrue(any("sorryAx" in p for p in problems))

    def test_axiom_outside_allowlist_rejected(self):
        text = self.transcript(
            "OMA guard: ok",
            NONCE,
            "'OMA.solution' depends on axioms: [propext, funext]",
        )
        problems = verify_candidate.audit(text, self.META, NONCE)
        self.assertTrue(any("outside the allowed set" in p for p in problems))

    def test_missing_axiom_report_line_rejected(self):
        text = self.transcript("OMA guard: ok", NONCE)
        problems = verify_candidate.audit(text, self.META, NONCE)
        self.assertTrue(any("expected exactly one" in p for p in problems))

    def test_duplicate_axiom_report_line_rejected(self):
        line = "'OMA.solution' depends on axioms: [propext]"
        text = self.transcript("OMA guard: ok", NONCE, line, line)
        problems = verify_candidate.audit(text, self.META, NONCE)
        self.assertTrue(any("found 2" in p for p in problems))

    def test_report_for_other_theorem_rejected(self):
        text = self.transcript(
            "OMA guard: ok",
            NONCE,
            "'Other.theorem' depends on axioms: [propext]",
        )
        problems = verify_candidate.audit(text, self.META, NONCE)
        self.assertTrue(any("OMA.solution" in p and "found 0" in p for p in problems))


if __name__ == "__main__":
    unittest.main(verbosity=2)
