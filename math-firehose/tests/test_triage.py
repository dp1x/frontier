"""Fully offline unit tests for math-firehose/triage.py (inline fixtures)."""

import hashlib
import io
import json
import os
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import triage as triage_module
from triage import build_lanes, cache_path_for, classify, classify_lane, triage


class ClassifyTests(unittest.TestCase):
    def test_physics_rejected(self):
        queue, reason = classify({"id": "p1", "kind": "physics", "title": "X"})
        self.assertEqual(queue, "rejected_kind")
        self.assertIn("physics", reason)

    def test_biology_rejected(self):
        queue, _ = classify({"id": "b1", "kind": "Biology", "title": "X"})
        self.assertEqual(queue, "rejected_kind")

    def test_warmup_to_queue0(self):
        queue, _ = classify({"id": "w1", "kind": "warmup", "title": "Small check"})
        self.assertEqual(queue, "queue0_warmup")

    def test_falsifiable_text_to_queue1(self):
        queue, reason = classify({
            "id": "f1", "kind": "open", "title": "Conjecture C",
            "statement": "Conjecture C is falsifiable: either prove it or refute it."})
        self.assertEqual(queue, "queue1_counterexample")
        self.assertIn("falsifiable", reason)

    def test_falsifiable_status_to_queue1(self):
        queue, _ = classify({"id": "f2", "kind": "open", "status": "falsifiable"})
        self.assertEqual(queue, "queue1_counterexample")

    def test_decidable_tag_to_queue1(self):
        queue, reason = classify({
            "id": "d1", "kind": "open", "tags": ["number-theory", "decidable"]})
        self.assertEqual(queue, "queue1_counterexample")
        self.assertIn("decidable", reason)

    def test_counterexample_kind_to_queue1(self):
        queue, _ = classify({"id": "c1", "kind": "counterexample"})
        self.assertEqual(queue, "queue1_counterexample")

    def test_open_problem_to_queue2(self):
        queue, _ = classify({
            "id": "o1", "kind": "open", "title": "Goldbach-style",
            "statement": "theorem o1 : ∀ n, ... := by sorry"})
        self.assertEqual(queue, "queue2_prover")

    def test_known_and_step_to_queue2(self):
        for kind in ("known", "step", "reduction"):
            queue, _ = classify({"id": f"k-{kind}", "kind": kind})
            self.assertEqual(queue, "queue2_prover", kind)

    def test_placeholder_answer_trap(self):
        problem = {"id": "erdos_142", "kind": "open",
                   "decl": "erdos_142.answer",
                   "title": "Erdos 142",
                   "statement": "def erdos_142.answer : ℕ := sorry"}
        queue, reason = classify(problem)
        self.assertEqual(queue, "human_review_placeholder")
        self.assertIn("sorry", reason)

    def test_placeholder_included_falls_through_to_queue2(self):
        problem = {"id": "erdos_142", "kind": "open",
                   "decl": "erdos_142.answer",
                   "statement": "def erdos_142.answer : ℕ := sorry"}
        queue, _ = classify(problem, include_placeholders=True)
        self.assertEqual(queue, "queue2_prover")

    def test_placeholder_flag_trap(self):
        queue, _ = classify({"id": "x1", "kind": "open", "placeholder": True,
                             "statement": "theorem x1 : ... := sorry"})
        self.assertEqual(queue, "human_review_placeholder")

    def test_rejected_kind_beats_placeholder(self):
        queue, _ = classify({"id": "p2", "kind": "physics",
                             "decl": "p2.answer",
                             "statement": "def p2.answer := sorry"})
        self.assertEqual(queue, "rejected_kind")

    def test_non_dict_problem_raises(self):
        with self.assertRaises(TypeError):
            classify("not a dict")


class TriageTests(unittest.TestCase):
    def test_missing_id_goes_to_rejected_kind(self):
        result = triage([{"kind": "open", "title": "No identifier"}])
        self.assertEqual(result["queue2_prover"], [])
        self.assertEqual(len(result["rejected_kind"]), 1)
        entry = result["rejected_kind"][0]
        self.assertIsNone(entry["id"])
        self.assertTrue(entry["reason"].startswith("missing_id"))
        self.assertEqual(entry["title"], "No identifier")

    def test_buckets_and_entry_shape(self):
        result = triage([
            {"id": "a", "kind": "warmup", "title": "Warm"},
            {"problem_id": "b", "kind": "open", "title": "Open one"},
            {"id": "c", "kind": "physics", "title": "Phys"},
        ])
        self.assertEqual([e["id"] for e in result["queue0_warmup"]], ["a"])
        self.assertEqual([e["id"] for e in result["queue2_prover"]], ["b"])
        self.assertEqual([e["id"] for e in result["rejected_kind"]], ["c"])
        for bucket in result.values():
            for entry in bucket:
                self.assertEqual(set(entry), {"id", "kind", "title", "reason"})

    def test_input_order_preserved_within_bucket(self):
        problems = [{"id": f"o{i}", "kind": "open", "title": str(i)}
                    for i in (3, 1, 2)]
        result = triage(problems)
        self.assertEqual([e["id"] for e in result["queue2_prover"]],
                         ["o3", "o1", "o2"])

    def test_placeholder_via_triage_and_include_flag(self):
        problem = {"id": "erdos_142", "kind": "open",
                   "decl": "erdos_142.answer",
                   "statement": "def erdos_142.answer : ℕ := sorry"}
        held = triage([problem])
        self.assertEqual([e["id"] for e in held["human_review_placeholder"]],
                         ["erdos_142"])
        included = triage([problem], include_placeholders=True)
        self.assertEqual(included["human_review_placeholder"], [])
        self.assertEqual([e["id"] for e in included["queue2_prover"]],
                         ["erdos_142"])

    def test_dict_wrapped_payload(self):
        result = triage({"problems": [{"id": "w", "kind": "warmup"}]})
        self.assertEqual([e["id"] for e in result["queue0_warmup"]], ["w"])

    def test_unknown_dict_shape_raises(self):
        with self.assertRaises(ValueError):
            triage({"mystery": []})


class CachePathTests(unittest.TestCase):
    def test_path_under_api_cache_with_hash_name(self):
        params = {"kind": "warmup", "limit": 3, "offset": 0, "q": ""}
        with tempfile.TemporaryDirectory() as tmp:
            path = cache_path_for(params, tmp)
            canonical = json.dumps(params, sort_keys=True,
                                   separators=(",", ":"), ensure_ascii=True)
            digest = hashlib.sha256(canonical.encode("utf-8")).hexdigest()[:16]
            self.assertEqual(path.name, f"problems-{digest}.json")
            self.assertEqual(path.parent, Path(tmp) / "api-cache")

    def test_api_cache_dir_accepted_directly(self):
        with tempfile.TemporaryDirectory() as tmp:
            api_cache = Path(tmp) / "api-cache"
            self.assertEqual(cache_path_for({"a": 1}, api_cache).parent, api_cache)

    def test_param_order_irrelevant_and_values_matter(self):
        with tempfile.TemporaryDirectory() as tmp:
            self.assertEqual(cache_path_for({"b": 2, "a": 1}, tmp),
                             cache_path_for({"a": 1, "b": 2}, tmp))
            self.assertNotEqual(cache_path_for({"a": 1}, tmp),
                                cache_path_for({"a": 2}, tmp))

    def test_pure_function_creates_nothing(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = cache_path_for({"kind": "open"}, tmp)
            self.assertFalse(path.exists())
            self.assertFalse(path.parent.exists())

    def test_default_uses_firehose_scratch_env(self):
        with tempfile.TemporaryDirectory() as tmp:
            with mock.patch.dict(os.environ, {"FIREHOSE_SCRATCH": tmp}):
                path = cache_path_for({"kind": "open"})
            self.assertEqual(path.parent, Path(tmp) / "api-cache")


class CliOfflineTests(unittest.TestCase):
    def test_offline_file_prints_triage_json_exit0(self):
        payload = [{"id": "w1", "kind": "warmup", "title": "Warm"},
                   {"id": "p1", "kind": "physics", "title": "Phys"}]
        with tempfile.TemporaryDirectory() as tmp:
            cache_file = Path(tmp) / "cache.json"
            cache_file.write_text(json.dumps(payload), encoding="utf-8")
            stdout = io.StringIO()
            with redirect_stdout(stdout):
                code = triage_module.main(["--offline", str(cache_file)])
            self.assertEqual(code, 0)
            result = json.loads(stdout.getvalue())
            self.assertEqual([e["id"] for e in result["queue0_warmup"]], ["w1"])
            self.assertEqual([e["id"] for e in result["rejected_kind"]], ["p1"])

    def test_offline_missing_file_exit3(self):
        stderr = io.StringIO()
        with redirect_stderr(stderr):
            code = triage_module.main(["--offline", "no-such-cache-file.json"])
        self.assertEqual(code, 3)
        self.assertIn("no-such-cache-file", stderr.getvalue())

    def test_network_error_exit3(self):
        stderr = io.StringIO()
        with mock.patch.object(triage_module, "fetch_problems",
                               side_effect=RuntimeError("GET x failed: HTTP 500 boom")), \
                redirect_stderr(stderr):
            code = triage_module.main(["--kind", "warmup", "--limit", "3"])
        self.assertEqual(code, 3)
        self.assertIn("HTTP 500 boom", stderr.getvalue())


class LaneTests(unittest.TestCase):
    def test_known_kind_to_known_lane(self):
        lane, reason = classify_lane({"id": "k1", "kind": "known", "title": "K"})
        self.assertEqual(lane, "known")
        self.assertIn("known", reason)

    def test_warmup_to_known_lane(self):
        lane, _ = classify_lane({"id": "w1", "kind": "warmup", "title": "W"})
        self.assertEqual(lane, "known")

    def test_proved_erdos_state_to_known_lane(self):
        lane, _ = classify_lane(
            {"id": "Erdos193.erdos_193_z2", "kind": "open", "erdosState": "proved"}
        )
        self.assertEqual(lane, "known")

    def test_step_with_reduction_to_steps_lane(self):
        lane, reason = classify_lane(
            {"id": "X.R1.H1", "kind": "step", "reduction": "X.R1", "title": "S"}
        )
        self.assertEqual(lane, "steps")
        self.assertIn("X.R1", reason)

    def test_falsifiable_to_cex_lane_with_known_bounds(self):
        lane, reason = classify_lane(
            {"id": "Erdos64.erdos_64", "kind": "open", "erdosState": "falsifiable"}
        )
        self.assertEqual(lane, "cex_smart")
        self.assertIn("n >= 20", reason)

    def test_decidable_erdos19_is_curated_to_steps(self):
        lane, reason = classify_lane(
            {"id": "Erdos19.erdos_19", "kind": "open", "erdosState": "decidable"}
        )
        self.assertEqual(lane, "steps")
        self.assertIn("formalization only", reason)

    def test_placeholder_trap_excluded(self):
        problem = {
            "id": "Erdos142.erdos_142",
            "kind": "open",
            "statement": "answer defined as sorry",
            "decl": "Erdos142.erdos_142.answer",
        }
        self.assertIsNone(classify_lane(problem))

    def test_physics_excluded(self):
        self.assertIsNone(classify_lane({"id": "p", "kind": "physics"}))

    def test_already_solved_excluded(self):
        self.assertIsNone(
            classify_lane({"id": "x", "kind": "known", "solution": "proofs/x.lean"})
        )

    def test_build_lanes_puts_each_problem_once(self):
        problems = [
            {"id": "w1", "kind": "warmup", "title": "W"},
            {"id": "s1", "kind": "step", "reduction": "s.R1", "title": "S"},
            {"id": "Erdos64.erdos_64", "kind": "open", "erdosState": "falsifiable"},
            {"id": "p1", "kind": "physics"},
            {"id": "o1", "kind": "open", "title": "hard open, no steps"},
        ]
        lanes = build_lanes(problems)
        self.assertEqual([e["id"] for e in lanes["known"]], ["w1"])
        self.assertEqual([e["id"] for e in lanes["steps"]], ["s1"])
        self.assertEqual([e["id"] for e in lanes["cex_smart"]], ["Erdos64.erdos_64"])
        self.assertEqual(
            lanes["cex_smart"][0]["bounds"],
            triage_module.KNOWN_BOUNDS["Erdos64.erdos_64"],
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
