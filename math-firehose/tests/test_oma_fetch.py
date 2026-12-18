"""Fully offline tests for math-firehose/oma_fetch.py.

Network calls are mocked; temp files live under R:\\firehose\\oma-fetch-tests
(created here, removed per test) and never under the system temp dir on C:.

Runnable via pytest or directly:
    python math-firehose/tests/test_oma_fetch.py
"""

from __future__ import annotations

import json
import os
import shutil
import sys
import unittest
import urllib.error
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import oma_fetch

BASE = Path(r"R:\firehose\oma-fetch-tests")


def http_error(url: str, code: int) -> urllib.error.HTTPError:
    return urllib.error.HTTPError(url, code, "boom", {"Retry-After": "0"}, None)


def ok_response(body: bytes):
    response = mock.MagicMock()
    response.read.return_value = body
    response.__enter__.return_value = response
    return response


class FetchUrlTests(unittest.TestCase):
    def setUp(self):
        self.dir = BASE / self._testMethodName
        self.dir.mkdir(parents=True, exist_ok=True)

    def tearDown(self):
        shutil.rmtree(self.dir, ignore_errors=True)

    def test_cached_file_returned_without_network(self):
        dest = self.dir / "cached.bin"
        dest.write_bytes(b"cached")
        with mock.patch.object(
            oma_fetch.urllib.request,
            "urlopen",
            side_effect=AssertionError("network must not be used"),
        ):
            self.assertEqual(oma_fetch.fetch_url("https://x/y", dest), b"cached")

    def test_retries_429_then_succeeds(self):
        dest = self.dir / "retry.bin"
        sleeps = []
        with mock.patch.object(
            oma_fetch.urllib.request,
            "urlopen",
            side_effect=[
                http_error("https://x/y", 429),
                http_error("https://x/y", 429),
                ok_response(b"done"),
            ],
        ), mock.patch.object(oma_fetch.time, "sleep", sleeps.append):
            self.assertEqual(oma_fetch.fetch_url("https://x/y", dest), b"done")
        self.assertEqual(dest.read_bytes(), b"done")
        self.assertEqual(len(sleeps), 2)

    def test_404_raises_file_not_found(self):
        dest = self.dir / "missing.bin"
        with mock.patch.object(
            oma_fetch.urllib.request,
            "urlopen",
            side_effect=http_error("https://x/y", 404),
        ):
            with self.assertRaises(FileNotFoundError):
                oma_fetch.fetch_url("https://x/y", dest)

    def test_exhausted_retries_raise_runtime_error(self):
        dest = self.dir / "dead.bin"
        with mock.patch.object(
            oma_fetch.urllib.request,
            "urlopen",
            side_effect=http_error("https://x/y", 503),
        ), mock.patch.object(oma_fetch.time, "sleep"):
            with self.assertRaises(RuntimeError):
                oma_fetch.fetch_url("https://x/y", dest, retries=2)


class HuggingFaceTests(unittest.TestCase):
    def setUp(self):
        self.dir = BASE / self._testMethodName
        self.dir.mkdir(parents=True, exist_ok=True)
        self.env = mock.patch.dict(os.environ, {"FIREHOSE_SCRATCH": str(self.dir)})
        self.env.start()

    def tearDown(self):
        self.env.stop()
        shutil.rmtree(self.dir, ignore_errors=True)

    def test_hf_siblings_parses_api(self):
        body = json.dumps(
            {"siblings": [{"rfilename": "a/b.lean"}, {"rfilename": "c.json"}]}
        ).encode()
        with mock.patch.object(oma_fetch, "fetch_url", return_value=body):
            self.assertEqual(
                oma_fetch.hf_siblings("Left-To-Solve/open-problems"),
                ["a/b.lean", "c.json"],
            )

    def test_hf_file_uses_exact_path_first(self):
        dest = self.dir / "out.lean"
        calls = []

        def fake_fetch(url, path, **kwargs):
            calls.append(url)
            path.write_bytes(b"body")
            return b"body"

        with mock.patch.object(
            oma_fetch, "hf_siblings", return_value=[]
        ), mock.patch.object(oma_fetch, "fetch_url", fake_fetch):
            self.assertEqual(
                oma_fetch.hf_file("reductions/x.R1.lean", "x.R1.lean", dest),
                b"body",
            )
        self.assertEqual(len(calls), 1)
        self.assertIn("reductions/x.R1.lean", calls[0])

    def test_hf_file_matches_sibling_basename(self):
        dest = self.dir / "out.lean"
        fetched = []

        def fake_fetch(url, path, **kwargs):
            if url.endswith("data/other/x.R1.lean"):
                path.write_bytes(b"body")
                return b"body"
            raise FileNotFoundError(url)

        with mock.patch.object(
            oma_fetch, "hf_siblings", return_value=["data/other/x.R1.lean"]
        ), mock.patch.object(oma_fetch, "fetch_url", fake_fetch):
            self.assertEqual(
                oma_fetch.hf_file("reductions/x.R1.lean", "x.R1.lean", dest),
                b"body",
            )
            fetched.append(dest.read_bytes())
        self.assertEqual(fetched, [b"body"])


class OmaFileTests(unittest.TestCase):
    def setUp(self):
        self.dir = BASE / self._testMethodName
        self.dir.mkdir(parents=True, exist_ok=True)
        self.env = mock.patch.dict(os.environ, {"FIREHOSE_SCRATCH": str(self.dir)})
        self.env.start()

    def tearDown(self):
        self.env.stop()
        shutil.rmtree(self.dir, ignore_errors=True)

    def test_cached_oma_file_returned_without_hf_or_github(self):
        dest = self.dir / "api-cache" / "upstream" / "reductions" / "x.R1.lean"
        dest.parent.mkdir(parents=True)
        dest.write_bytes(b"theorem x : True := trivial\n")
        with mock.patch.object(
            oma_fetch, "hf_file", side_effect=AssertionError("hf must be skipped")
        ):
            self.assertEqual(
                oma_fetch.fetch_oma_file("reductions", "x.R1"), dest
            )

    def test_hf_fallback_writes_cache(self):
        def fake_hf(relative, basename, dest):
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(b"from hf")
            return b"from hf"

        with mock.patch.object(oma_fetch, "hf_file", fake_hf):
            path = oma_fetch.fetch_oma_file("statements", "some-id")
        self.assertEqual(path.read_bytes(), b"from hf")

    def test_unknown_kind_raises(self):
        with self.assertRaises(ValueError):
            oma_fetch.fetch_oma_file("proofs", "x")


class ProblemDetailTests(unittest.TestCase):
    def setUp(self):
        self.dir = BASE / self._testMethodName
        self.dir.mkdir(parents=True, exist_ok=True)
        self.env = mock.patch.dict(os.environ, {"FIREHOSE_SCRATCH": str(self.dir)})
        self.env.start()

    def tearDown(self):
        self.env.stop()
        shutil.rmtree(self.dir, ignore_errors=True)

    def test_cache_hit(self):
        cache = self.dir / "api-cache" / "problem-Erdos64.erdos_64.json"
        cache.parent.mkdir(parents=True)
        cache.write_text(json.dumps({"id": "Erdos64.erdos_64", "kind": "open"}))
        with mock.patch.object(
            oma_fetch,
            "fetch_url",
            side_effect=AssertionError("network must not be used"),
        ):
            detail = oma_fetch.fetch_problem_detail("Erdos64.erdos_64")
        self.assertEqual(detail["kind"], "open")

    def test_list_endpoint_exact_match(self):
        payload = json.dumps(
            {"items": [{"id": "other"}, {"id": "want", "kind": "step"}]}
        ).encode()

        def fake_fetch(url, dest, **kwargs):
            if "/api/problem/" in url:
                raise FileNotFoundError(url)
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(payload)
            return payload

        with mock.patch.object(oma_fetch, "fetch_url", fake_fetch):
            detail = oma_fetch.fetch_problem_detail("want")
        self.assertEqual(detail["id"], "want")

    def test_missing_everywhere_raises(self):
        with mock.patch.object(
            oma_fetch, "fetch_url", side_effect=RuntimeError("rate limited")
        ), mock.patch.object(oma_fetch, "hf_file", return_value=None):
            with self.assertRaises(RuntimeError):
                oma_fetch.fetch_problem_detail("nope")


if __name__ == "__main__":
    unittest.main(verbosity=2)
