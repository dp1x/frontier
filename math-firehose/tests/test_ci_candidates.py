"""Offline unit tests for math-firehose/ci_candidates.py."""

import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import ci_candidates as cc


class BatchTests(unittest.TestCase):
    def test_batch_glob_and_limit(self):
        with tempfile.TemporaryDirectory() as tmp:
            batch = Path(tmp) / "math-firehose" / "candidates" / "batch"
            batch.mkdir(parents=True)
            for i in range(3):
                (batch / f"c{i}.lean").write_text("x", encoding="utf-8")
            (batch / "ignored.txt").write_text("x", encoding="utf-8")
            entries = cc.batch_candidates(tmp)
            self.assertEqual([e["id"] for e in entries], ["c0", "c1", "c2"])
            self.assertEqual(entries[0]["file"],
                             "math-firehose/candidates/batch/c0.lean")
            self.assertEqual(len(cc.batch_candidates(tmp, limit=2)), 2)

    def test_empty_batch(self):
        with tempfile.TemporaryDirectory() as tmp:
            self.assertEqual(cc.batch_candidates(tmp), [])


class ChangedTests(unittest.TestCase):
    def test_dispatch_glob_filters_prefixes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "math-firehose/candidates/proofs").mkdir(parents=True)
            (root / "math-firehose/candidates/proofs/A.lean").write_text(
                "x", encoding="utf-8")
            (root / "math-firehose/candidates/attempts").mkdir(parents=True)
            (root / "math-firehose/candidates/attempts/B.lean").write_text(
                "x", encoding="utf-8")
            files = cc.changed_candidates(tmp, event="workflow_dispatch")
        self.assertEqual(files, ["math-firehose/candidates/proofs/A.lean"])

    def test_missing_base_falls_back_to_glob(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "math-firehose/candidates/proofs").mkdir(parents=True)
            (root / "math-firehose/candidates/proofs/C.lean").write_text(
                "x", encoding="utf-8")
            files = cc.changed_candidates(tmp, event="push", base="", head="")
        self.assertEqual(files, ["math-firehose/candidates/proofs/C.lean"])

    def test_batch_files_excluded_from_changed_mode(self):
        # Batch files are verified by the parallel matrix, never twice.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "math-firehose/candidates/batch").mkdir(parents=True)
            (root / "math-firehose/candidates/batch/D.lean").write_text(
                "x", encoding="utf-8")
            self.assertEqual(
                cc.changed_candidates(tmp, event="workflow_dispatch"), [])
            self.assertEqual(len(cc.batch_candidates(tmp)), 1)


if __name__ == "__main__":
    unittest.main(verbosity=2)
