"""Tests for math-firehose/swarm/orchestrator.py (stdlib unittest only).

All scratch and ledger paths live under a temp dir created in setUp under
``R:\\firehose\\swarm-tests\\`` (or ``$FIREHOSE_SCRATCH/swarm-tests/``)
and are removed in tearDown.
"""

import json
import os
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

# math-firehose/ is the parent of tests/; repo root is its parent.
MATH_FIREHOSE_DIR = Path(__file__).resolve().parents[1]
REPO_ROOT = Path(__file__).resolve().parents[2]
if str(MATH_FIREHOSE_DIR) not in sys.path:
    sys.path.insert(0, str(MATH_FIREHOSE_DIR))

from swarm.orchestrator import Swarm, candidate_branch, write_receipt  # noqa: E402


class SwarmTestCase(unittest.TestCase):
    def setUp(self):
        scratch_env = os.environ.get("FIREHOSE_SCRATCH") or r"R:\firehose"
        self.base_root = Path(scratch_env) / "swarm-tests"
        self.base_root.mkdir(parents=True, exist_ok=True)
        self.tmp = Path(tempfile.mkdtemp(prefix="test-swarm-", dir=str(self.base_root)))
        self.scratch = self.tmp / "scratch"
        self.repo = self.tmp / "repo"
        self.repo.mkdir(parents=True, exist_ok=True)
        self.ledger = self.tmp / "ledgers" / "failures.jsonl"
        self.swarm = Swarm(
            repo_root=str(self.repo),
            scratch_root=str(self.scratch),
            ledger_path=str(self.ledger),
        )

    def tearDown(self):
        shutil.rmtree(self.tmp, ignore_errors=True)

    # -- cap enforcement --------------------------------------------------

    def test_max_concurrent_over_cap_value_error(self):
        with self.assertRaises(ValueError):
            Swarm(
                repo_root=str(self.repo),
                scratch_root=str(self.scratch),
                ledger_path=str(self.ledger),
                max_concurrent=21,
            )
        with self.assertRaises(ValueError):
            Swarm(
                repo_root=str(self.repo),
                scratch_root=str(self.scratch),
                ledger_path=str(self.ledger),
                max_concurrent=0,
            )

    def test_register_beyond_max_concurrent_runtime_error(self):
        swarm = Swarm(
            repo_root=str(self.repo),
            scratch_root=str(self.scratch),
            ledger_path=str(self.ledger),
            max_concurrent=20,
        )
        for i in range(20):
            swarm.register_agent(f"agent-{i}")
        self.assertEqual(len(swarm.active_agents), 20)
        with self.assertRaises(RuntimeError):
            swarm.register_agent("agent-20")

    def test_register_duplicate_and_unregister(self):
        self.swarm.register_agent("agent-1")
        with self.assertRaises(RuntimeError):
            self.swarm.register_agent("agent-1")
        self.assertTrue(self.swarm.unregister("agent-1"))
        self.assertFalse(self.swarm.unregister("agent-1"))
        # freed slot can be reused
        self.swarm.register_agent("agent-2")
        self.assertEqual(self.swarm.active_agents, {"agent-2"})

    # -- agent id sanitization ---------------------------------------------

    def test_agent_id_sanitization_rejects_path_traversal(self):
        for bad in ("../evil", "a/b", "a\\b", "..", "", "bad id", "a:b"):
            with self.subTest(agent_id=bad):
                with self.assertRaises(ValueError):
                    self.swarm.agent_scratch(bad)
                with self.assertRaises(ValueError):
                    self.swarm.create_agent_scratch(bad)
                with self.assertRaises(ValueError):
                    self.swarm.register_agent(bad)

    def test_agent_scratch_create_and_mark_done(self):
        path = self.swarm.agent_scratch("agent-1")
        self.assertEqual(path, self.scratch / "agents" / "agent-1")
        self.assertFalse(path.exists())
        created = self.swarm.create_agent_scratch("agent-1")
        self.assertEqual(created, path)
        self.assertTrue(path.is_dir())
        self.swarm.mark_done("agent-1")
        done = json.loads((path / "done.json").read_text(encoding="utf-8"))
        self.assertEqual(done["agent_id"], "agent-1")
        self.assertIn("finished_at", done)

    # -- usage / prune ------------------------------------------------------

    def test_scratch_usage_and_report(self):
        a = self.swarm.create_agent_scratch("agent-a")
        (a / "data.bin").write_bytes(b"x" * 100)
        b = self.swarm.create_agent_scratch("agent-b")
        (b / "data.bin").write_bytes(b"y" * 50)
        self.swarm.mark_done("agent-b")

        self.assertEqual(self.swarm.scratch_usage_bytes(), 150 + (b / "done.json").stat().st_size)
        report = self.swarm.usage_report()
        self.assertEqual(report["cap_bytes"], 3 * 1024 * 1024 * 1024)
        self.assertFalse(report["over_cap"])
        self.assertEqual(report["bytes"], report["bytes"])
        self.assertAlmostEqual(report["mib"], report["bytes"] / (1024 * 1024))
        by_id = {entry["id"]: entry for entry in report["agents"]}
        self.assertEqual(set(by_id), {"agent-a", "agent-b"})
        self.assertEqual(by_id["agent-a"]["bytes"], 100)
        self.assertFalse(by_id["agent-a"]["done"])
        self.assertTrue(by_id["agent-b"]["done"])

    def test_usage_report_over_cap(self):
        a = self.swarm.create_agent_scratch("agent-big")
        with (a / "big.bin").open("wb") as fh:
            fh.truncate(3 * 1024 * 1024 * 1024 + 1)
        report = self.swarm.usage_report()
        self.assertGreater(report["bytes"], report["cap_bytes"])
        self.assertTrue(report["over_cap"])

    def test_prune_finished_done_only_and_dry_run(self):
        done_dir = self.swarm.create_agent_scratch("agent-done")
        (done_dir / "work.txt").write_text("done", encoding="utf-8")
        self.swarm.mark_done("agent-done")
        open_dir = self.swarm.create_agent_scratch("agent-open")
        (open_dir / "work.txt").write_text("open", encoding="utf-8")

        would = self.swarm.prune_finished(dry_run=True)
        self.assertEqual(would, ["agent-done"])
        self.assertTrue(done_dir.is_dir())
        self.assertTrue(open_dir.is_dir())

        pruned = self.swarm.prune_finished()
        self.assertEqual(pruned, ["agent-done"])
        self.assertFalse(done_dir.exists())
        # unmarked dir is never deleted
        self.assertTrue(open_dir.is_dir())
        self.assertEqual((open_dir / "work.txt").read_text(encoding="utf-8"), "open")

    # -- ledger --------------------------------------------------------------

    def test_ledger_append_read_dedup_first_wins(self):
        first = {
            "target": "mo-1",
            "strategy": "induction",
            "breaks_at": "step case",
            "kind": "gap",
            "notes": "first",
            "ts": "2026-01-01T00:00:00+00:00",
        }
        duplicate = {
            "target": "mo-1",
            "strategy": "induction",
            "breaks_at": "step case",
            "kind": "other",
            "notes": "second",
            "ts": "2026-01-02T00:00:00+00:00",
        }
        other = {
            "target": "mo-1",
            "strategy": "induction",
            "breaks_at": "base case",
            "notes": "other-break",
        }
        self.swarm.append_failure(first)
        self.swarm.append_failure(duplicate)
        self.swarm.append_failure(other)

        # raw file has all three lines; dedup happens on read, first wins
        lines = self.ledger.read_text(encoding="utf-8").strip().splitlines()
        self.assertEqual(len(lines), 3)

        failures = self.swarm.read_failures()
        self.assertEqual(len(failures), 2)
        self.assertEqual(failures[0]["notes"], "first")
        self.assertEqual(failures[0]["kind"], "gap")
        self.assertEqual(failures[1]["notes"], "other-break")

        self.assertEqual(len(self.swarm.failures_for("mo-1")), 2)
        self.assertEqual(self.swarm.failures_for("mo-999"), [])

    def test_append_failure_missing_keys_value_error(self):
        base = {"target": "mo-1", "strategy": "s", "breaks_at": "b"}
        for missing in ("target", "strategy", "breaks_at"):
            with self.subTest(missing=missing):
                record = {k: v for k, v in base.items() if k != missing}
                with self.assertRaises(ValueError):
                    self.swarm.append_failure(record)
        self.assertFalse(self.ledger.exists())

    def test_append_failure_default_ts_and_optional_fields(self):
        stored = self.swarm.append_failure(
            {
                "target": "mo-2",
                "strategy": "rewrite",
                "breaks_at": "simp normal form",
                "agent": "codex",
                "model": "some-model",
                "lean_error": "unsolved goals",
                "salvage": "base case proved",
                "closeness": "one lemma away",
            }
        )
        self.assertIn("ts", stored)
        failures = self.swarm.read_failures("mo-2")
        self.assertEqual(len(failures), 1)
        self.assertEqual(failures[0]["agent"], "codex")
        self.assertEqual(failures[0]["model"], "some-model")
        self.assertEqual(failures[0]["lean_error"], "unsolved goals")
        self.assertEqual(failures[0]["salvage"], "base case proved")
        self.assertEqual(failures[0]["ts"], stored["ts"])

    def test_read_failures_missing_ledger_is_empty(self):
        self.assertEqual(self.swarm.read_failures(), [])
        self.assertEqual(self.swarm.failures_for("mo-1"), [])

    # -- candidate branch ------------------------------------------------------

    def test_candidate_branch_format(self):
        self.assertEqual(candidate_branch("mo-316312"), "firehose/mo-316312")
        self.assertEqual(Swarm.candidate_branch("mo-316312"), "firehose/mo-316312")
        self.assertEqual(self.swarm.candidate_branch("a/b"), "firehose/a-b")
        self.assertEqual(self.swarm.candidate_branch("a\\b"), "firehose/a-b")
        self.assertEqual(self.swarm.candidate_branch(" ../evil "), "firehose/evil")
        with self.assertRaises(ValueError):
            candidate_branch("")
        with self.assertRaises(ValueError):
            candidate_branch("   ")

    # -- receipt ----------------------------------------------------------------

    def test_write_receipt_refuses_without_ci_pass(self):
        out_dir = self.tmp / "receipts"
        for record in (
            {"target": "mo-1", "ci_status": "fail", "ci_url": "https://example.invalid/1"},
            {"target": "mo-1", "ci_status": "pass"},
            {"target": "mo-1", "ci_url": "https://example.invalid/1"},
            {"target": "mo-1", "ci_status": "pass", "ci_url": ""},
        ):
            with self.subTest(record=record):
                with self.assertRaises(ValueError):
                    write_receipt(str(out_dir), record)
                with self.assertRaises(ValueError):
                    self.swarm.write_receipt(str(out_dir), record)
        self.assertFalse((out_dir / "mo-1.json").exists())

    def test_write_receipt_after_ci_pass_passthrough(self):
        out_dir = self.tmp / "receipts"
        record = {
            "target": "mo-1",
            "ci_status": "pass",
            "ci_url": "https://example.invalid/actions/runs/1",
            "agent": "agent-1",
            "extra_field": "kept",
        }
        written = write_receipt(str(out_dir), record)
        self.assertEqual(written, out_dir / "mo-1.json")
        on_disk = json.loads(written.read_text(encoding="utf-8"))
        self.assertEqual(on_disk, record)

    # -- plan ---------------------------------------------------------------------

    def test_plan_includes_ledger_failure_count_and_steps(self):
        plan = self.swarm.plan("mo-1")
        self.assertEqual(plan["target"], "mo-1")
        self.assertEqual(plan["known_failures"], 0)
        self.assertEqual(len(plan["steps"]), 6)

        self.swarm.append_failure(
            {"target": "mo-1", "strategy": "s1", "breaks_at": "b1"}
        )
        self.swarm.append_failure(
            {"target": "mo-1", "strategy": "s2", "breaks_at": "b2"}
        )
        self.swarm.append_failure(
            {"target": "mo-other", "strategy": "s3", "breaks_at": "b3"}
        )

        plan = self.swarm.plan("mo-1")
        self.assertEqual(plan["known_failures"], 2)
        steps = plan["steps"]
        self.assertIn("decompose", steps[0].lower())
        self.assertIn("helper lemmas", steps[0].lower())
        self.assertIn("sketch", steps[0].lower())
        self.assertIn("failures ledger", steps[1].lower())
        self.assertIn("/api/failures", steps[1])
        self.assertIn("not called", steps[1].lower())
        self.assertIn("external", steps[1].lower())
        self.assertIn("dispatch", steps[2].lower())
        self.assertIn("strategies", steps[2].lower())
        self.assertIn("math-firehose/lint.py", steps[3])
        self.assertIn("lint", steps[3].lower())
        self.assertIn("firehose/mo-1", steps[4])
        self.assertIn("GitHub Actions", steps[4])
        self.assertIn("never local parallel lake builds", steps[4].lower())
        self.assertIn("receipt only after ci passes", steps[5].lower())

    # -- lint -----------------------------------------------------------------------

    def test_lint_candidate_missing_linter_degrades(self):
        # self.repo has no math-firehose/lint.py, regardless of whether the
        # parallel linter subagent has created the real one in the repo.
        candidate = self.tmp / "candidate.lean"
        candidate.write_text("theorem x : True := trivial\n", encoding="utf-8")
        code, output = self.swarm.lint_candidate(str(candidate))
        self.assertEqual(code, 2)
        self.assertTrue(output.startswith("lint.py not found:"), output)


if __name__ == "__main__":
    unittest.main(verbosity=2)
