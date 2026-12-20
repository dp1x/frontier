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
from triage import rank_tractable, tractability_features, tractability_score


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


class DedupGateTests(unittest.TestCase):
    FC_SORRY = """namespace Erdos91

lemma erdos_91.test.unitSquare_optimal : IsOptimal unitSquare 4 := by
  sorry

lemma erdos_91.other : True := by
  trivial

end Erdos91
"""

    FC_PROVED = """namespace Erdos91

lemma erdos_91.test.unitSquare_optimal : IsOptimal unitSquare 4 := by
  -- no sorry here
  have h : True := by trivial
  exact h

lemma erdos_91.other : True := by
  sorry

end Erdos91
"""

    def test_load_solved_payload_dict_and_list(self):
        payload = {"solved": [{"problem_id": "a"}, {"id": "b"}, {"x": 1}]}
        self.assertEqual(triage_module.load_solved_payload(payload), {"a", "b"})
        self.assertEqual(
            triage_module.load_solved_payload([{"problem_id": "c"}]), {"c"})

    def test_load_solved_payload_rejects_bad_shape(self):
        with self.assertRaises(ValueError):
            triage_module.load_solved_payload({"solved": "nope"})

    def test_match_open_pr_title_and_branch(self):
        prs = triage_module.load_open_pr_payload([
            {"number": 1, "title": "Proof for Foo.bar", "headRefName": "x"},
            {"number": 2, "title": "other", "headRefName": "oma/Foo.baz"},
        ])
        self.assertEqual(triage_module.match_open_pr("Foo.bar", prs)["number"], 1)
        self.assertEqual(triage_module.match_open_pr("Foo.baz", prs)["number"], 2)
        self.assertIsNone(triage_module.match_open_pr("Foo.qux", prs))

    def test_fc_file_for_id_conventions(self):
        paths = [
            "FormalConjectures/ErdosProblems/91.lean",
            "FormalConjectures/Oeis/A158110.lean",
            "FormalConjectures/ComplexityTheory.lean",
        ]
        self.assertEqual(triage_module.fc_file_for_id("Erdos91.x", paths),
                         "FormalConjectures/ErdosProblems/91.lean")
        self.assertEqual(triage_module.fc_file_for_id("OeisA158110.a_0", paths),
                         "FormalConjectures/Oeis/A158110.lean")
        self.assertEqual(
            triage_module.fc_file_for_id("ComplexityTheory.P_subset_BPP", paths),
            "FormalConjectures/ComplexityTheory.lean")
        self.assertIsNone(triage_module.fc_file_for_id("Nope.nothing", paths))

    def test_declaration_has_sorry(self):
        decl = "Erdos91.erdos_91.test.unitSquare_optimal"
        self.assertTrue(triage_module.declaration_has_sorry(self.FC_SORRY, decl))
        self.assertFalse(triage_module.declaration_has_sorry(self.FC_PROVED, decl))
        self.assertIsNone(
            triage_module.declaration_has_sorry(self.FC_SORRY, "Erdos91.missing"))
        # A sorry in a comment (or another declaration) does not count.
        commented = self.FC_PROVED.replace("-- no sorry here", "-- sorry")
        self.assertFalse(triage_module.declaration_has_sorry(commented, decl))

    def test_dedup_index_precedence_and_fc_main(self):
        index = triage_module.DedupIndex(
            solved_ids={"a"},
            open_prs=[{"number": 7, "title": "b", "headRefName": ""}],
            fc_files={"FormalConjectures/ErdosProblems/91.lean": self.FC_PROVED},
            fc_paths=["FormalConjectures/ErdosProblems/91.lean"],
            hf_ids={"d"},
        )
        self.assertEqual(index.check("a")[0], "api_solved")
        self.assertEqual(index.check("b")[0], "open_pr")
        self.assertEqual(index.check("d")[0], "hf_dataset")
        # Proved in main -> drop; still sorry -> keep.
        self.assertEqual(
            index.check("Erdos91.erdos_91.test.unitSquare_optimal")[0],
            "formal_conjectures_main")
        self.assertEqual(index.check("Erdos91.erdos_91.other")[0], "keep")
        self.assertEqual(index.check("unknown")[0], "keep")

    def test_apply_dedup_counts_and_dropped_records(self):
        lanes = {
            "known": [{"id": "a"}, {"id": "k"}],
            "steps": [{"id": "b"}],
            "cex_smart": [],
        }
        index = triage_module.DedupIndex(
            solved_ids={"a"},
            open_prs=[{"number": 7, "title": "b", "headRefName": ""}])
        outcome = triage_module.apply_dedup(lanes, index)
        self.assertEqual([e["id"] for e in outcome["lanes"]["known"]], ["k"])
        self.assertEqual(outcome["lanes"]["steps"], [])
        self.assertEqual(outcome["counts"]["kept"], 1)
        self.assertEqual(outcome["counts"]["dropped"], 2)
        self.assertEqual(outcome["counts"]["api_solved"], 1)
        self.assertEqual(outcome["counts"]["open_pr"], 1)
        self.assertEqual({d["lane"] for d in outcome["dropped"]},
                         {"known", "steps"})

    def test_load_dedup_index_from_cache(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp) / "api-cache"
            (base / "fc-main").mkdir(parents=True)
            (base / "solved.json").write_text(
                json.dumps({"solved": [{"problem_id": "s1"}]}), encoding="utf-8")
            (base / "oma-open-prs.json").write_text(
                json.dumps([{"number": 3, "title": "p1", "headRefName": ""}]),
                encoding="utf-8")
            rel = "FormalConjectures/ErdosProblems/91.lean"
            (base / "fc-main-paths.json").write_text(
                json.dumps([rel]), encoding="utf-8")
            (base / "fc-main" / rel).parent.mkdir(parents=True)
            (base / "fc-main" / rel).write_text(self.FC_PROVED, encoding="utf-8")
            index = triage_module.load_dedup_index(tmp)
            self.assertEqual(index.check("s1")[0], "api_solved")
            self.assertEqual(index.check("p1")[0], "open_pr")
            self.assertEqual(
                index.check("Erdos91.erdos_91.test.unitSquare_optimal")[0],
                "formal_conjectures_main")

    def test_cli_dedup_filters_lanes(self):
        payload = [
            {"id": "Erdos91.erdos_91.test.unitSquare_optimal", "kind": "warmup"},
            {"id": "Kept.warmup", "kind": "warmup"},
        ]
        with tempfile.TemporaryDirectory() as tmp:
            offline = Path(tmp) / "problems.json"
            offline.write_text(json.dumps(payload), encoding="utf-8")
            cache = Path(tmp) / "api-cache"
            cache.mkdir()
            (cache / "solved.json").write_text(
                json.dumps({"solved": [
                    {"problem_id": "Erdos91.erdos_91.test.unitSquare_optimal"}]}),
                encoding="utf-8")
            lanes_out = Path(tmp) / "lanes"
            with redirect_stderr(io.StringIO()):
                code = triage_module.main([
                    "--offline", str(offline),
                    "--lanes-out", str(lanes_out),
                    "--dedup", "--dedup-cache", str(cache),
                ])
            self.assertEqual(code, 0)
            known = json.loads((lanes_out / "known.json").read_text(encoding="utf-8"))
            self.assertEqual([e["id"] for e in known], ["Kept.warmup"])
            report = json.loads(
                (lanes_out / "dedup-report.json").read_text(encoding="utf-8"))
            self.assertEqual(report["counts"]["dropped"], 1)

    def test_prioritise_known_puts_known_kind_first(self):
        entries = [
            {"id": "w", "kind": "warmup", "title": "x"},
            {"id": "k2", "kind": "known", "title": "longer title"},
            {"id": "k1", "kind": "known", "title": "short"},
        ]
        self.assertEqual([e["id"] for e in triage_module.prioritise_known(entries)],
                         ["k1", "k2", "w"])


class LiveCheckTests(unittest.TestCase):
    """Offline tests for the Phase 12 live per-target Step 0 checks."""

    def test_structural_ancestors_nearest_first(self):
        self.assertEqual(
            triage_module.structural_ancestors("X.R2.H1.R1"),
            ["X.R2.H1", "X.R2"])
        self.assertEqual(
            triage_module.structural_ancestors("X.R2.H1"), ["X.R2"])
        self.assertEqual(triage_module.structural_ancestors("X"), [])

    def test_rate_limiter_slides_window(self):
        now = [0.0]
        sleeps = []

        def clock():
            return now[0]

        def sleep(seconds):
            sleeps.append(seconds)
            now[0] += seconds

        limiter = triage_module.SearchRateLimiter(
            max_calls=2, period_s=60.0, clock=clock, sleep=sleep)
        limiter.acquire()
        limiter.acquire()
        limiter.acquire()
        self.assertEqual(len(sleeps), 1)
        self.assertAlmostEqual(sleeps[0], 60.05, places=2)

    def _problem_fetcher(self, problems):
        def fetch(url):
            pid = url.rsplit("/", 1)[-1]
            return problems.get(pid)
        return fetch

    def _empty_runner(self, path):
        return {"total_count": 0, "items": []}

    def test_clean_target(self):
        problems = {"X.R2.H1": {"id": "X.R2.H1", "parent": "X",
                                "solved": False, "blocked": False,
                                "refuted": False, "reduction_pr": None}}
        with tempfile.TemporaryDirectory() as tmp:
            result = triage_module.live_target_check(
                "X.R2.H1", cache_dir=tmp, runner=self._empty_runner,
                problem_fetcher=self._problem_fetcher(problems))
        self.assertEqual(result["verdict"], "clean")
        self.assertTrue(result["clean"])
        self.assertEqual(result["parent"], "X")

    def test_parent_proof_pr_contests_child(self):
        problems = {
            "X.R2.H1": {"id": "X.R2.H1", "parent": "X", "solved": False,
                        "blocked": False, "refuted": False,
                        "reduction_pr": None},
            "X.R2.H1.R1": {"id": "X.R2.H1.R1", "parent": "X.R2.H1",
                           "solved": False, "blocked": False,
                           "refuted": False, "reduction_pr": None},
        }

        def runner(path):
            if "/pulls/11/files" in path:
                return [{"filename": "proofs/X.R2.H1.lean"}]
            if "X.R2.H1" in path:
                return {"total_count": 1, "items": [
                    {"number": 11, "title": "X.R2.H1",
                     "html_url": "https://example/11"}]}
            return {"total_count": 0, "items": []}

        with tempfile.TemporaryDirectory() as tmp:
            result = triage_module.live_target_check(
                "X.R2.H1.R1", cache_dir=tmp, runner=runner,
                problem_fetcher=self._problem_fetcher(problems),
                log=lambda _m: None)
        self.assertIn("open_proof_pr:X.R2.H1#11", result["reasons"])
        self.assertEqual(result["verdict"], "contested")

    def test_reduction_cap(self):
        problems = {"X.R2.H1": {"id": "X.R2.H1", "parent": "X",
                                "solved": False, "blocked": False,
                                "refuted": False, "reduction_pr": None}}

        def frontier_fetcher(url):
            return {"files": [{"path": f"reductions/X.R2.H1.R{i}.lean"}
                              for i in (1, 2, 3)]}

        with tempfile.TemporaryDirectory() as tmp:
            result = triage_module.live_target_check(
                "X.R2.H1", cache_dir=tmp, runner=self._empty_runner,
                problem_fetcher=self._problem_fetcher(problems),
                frontier_fetcher=frontier_fetcher, for_reduction=True)
        self.assertEqual(result["existing_reductions"]["count"], 3)
        self.assertTrue(result["existing_reductions"]["at_cap"])
        self.assertIn("reductions_at_cap", result["reasons"])
        self.assertEqual(result["verdict"], "premature")

    def test_search_results_are_cached(self):
        problems = {"X.R2.H1": {"id": "X.R2.H1", "parent": "X",
                                "solved": False, "blocked": False,
                                "refuted": False, "reduction_pr": None}}
        calls = []

        def runner(path):
            calls.append(path)
            return {"total_count": 0, "items": []}

        with tempfile.TemporaryDirectory() as tmp:
            for _ in range(2):
                triage_module.live_target_check(
                    "X.R2.H1", cache_dir=tmp, runner=runner,
                    problem_fetcher=self._problem_fetcher(problems))
            # Two nodes (X.R2.H1, X.R2) searched once each, then cached.
            self.assertEqual(len(calls), 2)

    def test_load_dedup_index_merges_live_search_cache(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp) / "api-cache"
            (base / "live" / "pr-search").mkdir(parents=True)
            (base / "live" / "pr-search" / "Foo.bar.json").write_text(
                json.dumps({"fetched_at": 1.0, "prs": [
                    {"number": 9, "title": "Foo.bar", "headRefName": ""}]}),
                encoding="utf-8")
            index = triage_module.load_dedup_index(tmp)
        self.assertEqual(index.check("Foo.bar")[0], "open_pr")


class TractabilityTests(unittest.TestCase):
    def test_short_elementary_beats_deep_monster(self):
        short = {
            "id": "short", "kind": "known",
            "title": "Finite sum identity",
            "excerpt": "For a finite set, the sum of two even numbers is even.",
            "statement": "theorem OMA.solution : ∀ (s : Finset Nat), "
                         "s.sum id = s.sum id := by sorry",
        }
        monster = {
            "id": "monster", "kind": "open",
            "title": "Hilbert fifth problem",
            "excerpt": "Every locally compact group is a Lie group.",
            "statement": "import Mathlib.AlgebraicGeometry.Scheme\n"
                         "theorem OMA.solution : ∀ (G : Type) [Group G] "
                         "[TopologicalSpace G] [LocallyCompactSpace G], "
                         "∀ (H : Subgroup G), ∃ (n : Nat), "
                         "∀ (U : Set G), ¬ (∀ x ∈ U, True) → "
                         "MeasureTheory.MeasureSpace G → "
                         "CategoryTheory.Category (Scheme G) := by sorry",
        }
        a = tractability_score(short)
        b = tractability_score(monster)
        self.assertEqual(a["verdict"], "tractable")
        self.assertEqual(b["verdict"], "reject")
        self.assertGreater(a["score"], b["score"])

    def test_features_count_operators_and_imports(self):
        features = tractability_features(
            {"id": "x"},
            "import Mathlib.Data.ZMod.Basic\n"
            "theorem t : ∀ n : Nat, ∃ m : ZMod 7, m = m ∧ (n = n ∨ n = n) := by sorry")
        self.assertIn("Mathlib.Data.ZMod.Basic", features["imports"])
        self.assertEqual(features["quantifiers"], 2)
        self.assertGreaterEqual(features["connectives"], 2)
        self.assertIn("ZMod", features["elementary_hits"])

    def test_placeholder_answer_rejected(self):
        result = tractability_score(
            {"id": "p", "kind": "known",
             "statement": "def bad.answer := sorry"})
        self.assertTrue(result["rejected"])
        self.assertEqual(result["verdict"], "reject")

    def test_rank_tractable_sorts_and_limits(self):
        entries = [
            {"id": "hard", "kind": "open",
             "statement": "theorem t : ∀ x : Set Unit, MeasureTheory x := by sorry"},
            {"id": "easy", "kind": "known",
             "statement": "theorem t : (3 : Nat) + 4 = 7 := by sorry"},
        ]
        ranked = rank_tractable(entries, limit=1)
        self.assertEqual(len(ranked), 1)
        self.assertEqual(ranked[0]["id"], "easy")
        self.assertIn("tractability", ranked[0])



if __name__ == "__main__":
    unittest.main(verbosity=2)
