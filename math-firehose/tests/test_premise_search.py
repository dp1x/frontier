"""Offline unit tests for math-firehose/premise_search.py."""

import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import premise_search as ps


LOOGLE_PAYLOAD = {
    "count": 2,
    "hits": [
        {"name": "Nat.add_comm", "type": " (n m : Nat) : n + m = m + n",
         "module": "Init.Data.Nat.Basic", "doc": None},
        {"name": "Nat.add_comm'", "type": " (n m : Nat) : m + n = n + m",
         "module": "Mathlib.Algebra.X", "doc": "swap"},
    ],
}

LEANSEARCH_PAYLOAD = [[
    {"result": {"name": ["Nat", "add_comm"],
                "module_name": ["Init", "Data", "Nat", "Basic"],
                "signature": "n + m = m + n",
                "informal_name": "addition is commutative"}},
]]


class LoogleTests(unittest.TestCase):
    def test_query_normalises_and_caches(self):
        calls = []

        def fake_fetch(url):
            calls.append(url)
            return LOOGLE_PAYLOAD

        with tempfile.TemporaryDirectory() as tmp:
            first = ps.query_loogle("Nat.add_comm", limit=1, cache_dir=tmp,
                                    fetch=fake_fetch)
            second = ps.query_loogle("Nat.add_comm", limit=1, cache_dir=tmp,
                                     fetch=fake_fetch)
        self.assertEqual(len(calls), 1, "second query must hit the cache")
        self.assertEqual(first, second)
        self.assertEqual(first[0]["source"], "loogle")
        self.assertEqual(first[0]["name"], "Nat.add_comm")
        self.assertEqual(first[0]["module"], "Init.Data.Nat.Basic")
        self.assertEqual(len(first), 1)  # limit respected

    def test_cache_path_deterministic_and_query_sensitive(self):
        with tempfile.TemporaryDirectory() as tmp:
            a = ps.cache_path("loogle", "x + y", tmp)
            b = ps.cache_path("loogle", "x + y", tmp)
            c = ps.cache_path("loogle", "x * y", tmp)
        self.assertEqual(a, b)
        self.assertNotEqual(a, c)
        self.assertEqual(a.parent.name, "premise")


class LeansearchTests(unittest.TestCase):
    def test_post_payload_and_normalisation(self):
        seen = {}

        def fake_fetch(url, payload=None):
            seen["url"] = url
            seen["payload"] = payload
            return LEANSEARCH_PAYLOAD

        with tempfile.TemporaryDirectory() as tmp:
            hits = ps.query_leansearch("sum of two even numbers", limit=3,
                                       cache_dir=tmp, fetch=fake_fetch)
        self.assertEqual(seen["url"], ps.LEANSEARCH_URL)
        self.assertEqual(seen["payload"],
                         {"query": ["sum of two even numbers"], "num_results": 3})
        self.assertEqual(hits[0]["name"], "Nat.add_comm")
        self.assertEqual(hits[0]["module"], "Init.Data.Nat.Basic")
        self.assertEqual(hits[0]["doc"], "addition is commutative")


class LocalTests(unittest.TestCase):
    def test_searches_cached_lean_files(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "upstream"
            (root / "statements").mkdir(parents=True)
            (root / "statements" / "x.lean").write_text(
                "theorem foo : Nat.Prime 2 := by decide\n", encoding="utf-8")
            (root / "statements" / "y.lean").write_text(
                "theorem bar : True := trivial\n", encoding="utf-8")
            hits = ps.search_local("Nat.Prime", local_root=root)
        self.assertEqual(len(hits), 1)
        self.assertEqual(hits[0]["name"], "x.lean")
        self.assertEqual(hits[0]["line"], 1)

    def test_limit_and_empty_query(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for i in range(5):
                (root / f"f{i}.lean").write_text("lemma shared : True := by trivial\n",
                                                encoding="utf-8")
            self.assertEqual(len(ps.search_local("shared", local_root=root,
                                                 limit=2)), 2)
            self.assertEqual(ps.search_local("   ", local_root=root), [])


class SearchTests(unittest.TestCase):
    def test_source_failure_is_reported_not_raised(self):
        def boom(url, payload=None):
            raise RuntimeError("HTTP 500")

        with tempfile.TemporaryDirectory() as tmp:
            outcome = ps.search("q", sources=("loogle", "leansearch"),
                                cache_dir=tmp, fallback=False,
                                fetchers={"loogle": boom, "leansearch": boom})
        self.assertEqual(outcome["results"], [])
        self.assertEqual(set(outcome["errors"]), {"loogle", "leansearch"})

    def test_results_merged_across_sources(self):
        def loogle(url):
            return LOOGLE_PAYLOAD

        def lean(url, payload=None):
            return LEANSEARCH_PAYLOAD

        with tempfile.TemporaryDirectory() as tmp:
            outcome = ps.search("q", sources=("loogle", "leansearch"),
                                cache_dir=tmp,
                                fetchers={"loogle": loogle, "leansearch": lean})
        self.assertEqual([hit["source"] for hit in outcome["results"]],
                         ["loogle", "loogle", "leansearch"])

    def test_source_comment_format(self):
        self.assertEqual(
            ps.source_comment("https://github.com/x/y/blob/main/z.lean"),
            "-- Source: https://github.com/x/y/blob/main/z.lean (via LTS Wiki)")

    def test_http_500_is_reported_not_raised(self):
        def boom(url, payload=None):
            raise RuntimeError(f"{url}: HTTP 500 (the service may be down)")

        with tempfile.TemporaryDirectory() as tmp:
            outcome = ps.search("q", sources=("leansearch",), cache_dir=tmp,
                                fetchers={"leansearch": boom}, fallback=False)
        self.assertEqual(outcome["results"], [])
        self.assertIn("HTTP 500", outcome["errors"]["leansearch"])

    def test_premise_search_fallback_only_when_empty(self):
        calls = []

        def empty_loogle(url):
            calls.append("loogle")
            return {"hits": []}

        def fallback_fetch(url, timeout=10):
            calls.append("premise_search")
            return {"results": [{"name": "Nat.add_comm", "module": "Init",
                                 "signature": "n + m = m + n"}]}

        with tempfile.TemporaryDirectory() as tmp:
            outcome = ps.search(
                "q", sources=("loogle",), cache_dir=tmp,
                fetchers={"loogle": empty_loogle,
                          "premise_search": fallback_fetch})
        self.assertEqual(calls, ["loogle", "premise_search"])
        self.assertEqual(outcome["results"][0]["source"], "premise_search")
        self.assertEqual(outcome["results"][0]["name"], "Nat.add_comm")

    def test_no_fallback_when_primary_found_something(self):
        calls = []

        def loogle(url):
            calls.append("loogle")
            return LOOGLE_PAYLOAD

        def fallback_fetch(url, timeout=10):  # pragma: no cover - must not run
            calls.append("premise_search")
            return {"results": []}

        with tempfile.TemporaryDirectory() as tmp:
            ps.search("q", sources=("loogle",), cache_dir=tmp,
                      fetchers={"loogle": loogle,
                                "premise_search": fallback_fetch})
        self.assertEqual(calls, ["loogle"])

    def test_pins_are_the_pinned_commits(self):
        self.assertEqual(ps.FORMAL_CONJECTURES_PIN,
                         "9097e2f90e66d2f6244209cb1c07f7120d17ec53")
        self.assertEqual(ps.MATHLIB_PIN,
                         "0df444a360eaa60ab8c11dca51a86af692955474")


if __name__ == "__main__":
    unittest.main(verbosity=2)
