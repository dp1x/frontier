"""Premise retrieval for math-firehose provers (Phase 9).

Stop agents from hallucinating Mathlib lemma names: before writing tactics a
prover queries the real libraries and gets back exact declaration names,
types and modules.

Sources
-------
loogle
    ``GET https://loogle.lean-lang.org/json?q=<query>`` -- syntactic / type
    pattern search over Mathlib (no key, fast). Rate limited to the published
    3 requests / 30 s (one request every ``LOOGLE_MIN_INTERVAL`` seconds).
leansearch
    ``POST https://leansearch.net/search`` with
    ``{"query": [q], "num_results": n}`` -- natural-language search. The
    public service is rate limited (one request per ``LEANSEARCH_MIN_INTERVAL``
    seconds) and can be down (HTTP 500): failures are reported, never raised.
local
    Scan already-cached material on the firehose scratch disk
    (``api-cache/upstream/**/*.lean``, ``api-cache/hf/**`` text files and any
    ``--local-root``). Parquet files are skipped (no pyarrow requirement).
premise_search (fallback)
    ``https://premise-search.com`` is best-effort: the endpoint is
    configurable via ``PREMISE_SEARCH_URL`` (``{query}`` placeholder) and is
    only tried when the primary sources return nothing. A dead site is
    reported in ``errors``, never raised. Cached ``Left-To-Solve/lean-proofs``
    snippets remain available through ``local``.

Every network response is cached under
``$FIREHOSE_SCRATCH/api-cache/premise/<source>-<sha256(query)[:16]>.json`` so a
prover loop never re-hits a rate-limited API for the same query.

Provenance rule
---------------
If a lemma is adapted from LTS Wiki, the submission must keep the mandatory
comment ``-- Source: <GitHub link> (via LTS Wiki)``; use ``source_comment``
to format it exactly.

Library pin
-----------
All premise names must exist in the pinned libraries: formal-conjectures
``9097e2f90e66d2f6244209cb1c07f7120d17ec53`` and Mathlib
``0df444a360eaa60ab8c11dca51a86af692955474``. A theorem that only exists on
formal-conjectures ``main`` is NOT a citable premise at the pin.

Usage
-----
    python math-firehose/premise_search.py "Nat.Prime two" --limit 5
    python math-firehose/premise_search.py "sum of two even numbers" \
        --source leansearch --json
    python math-firehose/premise_search.py "Finset.card_pair" --source local
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

__all__ = [
    "LOOGLE_URL",
    "LEANSEARCH_URL",
    "PREMISE_SEARCH_URL",
    "FORMAL_CONJECTURES_PIN",
    "MATHLIB_PIN",
    "cache_path",
    "query_loogle",
    "query_leansearch",
    "query_premise_search",
    "search_local",
    "search",
    "source_comment",
    "main",
]

LOOGLE_URL = "https://loogle.lean-lang.org/json"
LEANSEARCH_URL = "https://leansearch.net/search"
PREMISE_SEARCH_URL = os.environ.get(
    "PREMISE_SEARCH_URL", "https://premise-search.com/api/search?q={query}")
USER_AGENT = "math-firehose-premise/1.0"
LEANSEARCH_MIN_INTERVAL = 2.0  # seconds between leansearch.net requests
LOOGLE_MIN_INTERVAL = 10.0  # 3 requests / 30 s published loogle limit
RETRIES = 3
SOURCES = ("loogle", "leansearch", "local")
# Only tried after the primary sources return nothing (best-effort site).
FALLBACK_SOURCES = ("premise_search",)

# The libraries every premise must exist in (see the module docstring).
FORMAL_CONJECTURES_PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_PIN = "0df444a360eaa60ab8c11dca51a86af692955474"

_last_request: dict[str, float] = {}


def scratch_root() -> Path:
    return Path(os.environ.get("FIREHOSE_SCRATCH") or r"R:\firehose")


def cache_path(source: str, query: str, cache_dir=None) -> Path:
    """Deterministic cache file for one (source, query) pair (pure)."""
    base = Path(cache_dir) if cache_dir is not None else scratch_root()
    if base.name.lower() != "api-cache":
        base = base / "api-cache"
    digest = hashlib.sha256(
        json.dumps([source, query], sort_keys=True,
                   separators=(",", ":")).encode("utf-8")
    ).hexdigest()[:16]
    return base / "premise" / f"{source}-{digest}.json"


def _throttle(host: str, min_interval: float) -> None:
    now = time.monotonic()
    last = _last_request.get(host, 0.0)
    wait = min_interval - (now - last)
    if wait > 0:
        time.sleep(wait)
    _last_request[host] = time.monotonic()


def _http_json(url: str, *, payload=None, timeout: int = 45) -> object:
    """GET (or POST JSON when ``payload`` is given) and parse JSON."""
    host = urllib.parse.urlsplit(url).netloc
    headers = {"User-Agent": USER_AGENT, "Accept": "application/json"}
    data = None
    if payload is not None:
        data = json.dumps(payload).encode("utf-8")
        headers["Content-Type"] = "application/json"
    last: Exception | None = None
    for attempt in range(RETRIES):
        try:
            if host == "leansearch.net":
                _throttle(host, LEANSEARCH_MIN_INTERVAL)
            elif host == "loogle.lean-lang.org":
                _throttle(host, LOOGLE_MIN_INTERVAL)
            request = urllib.request.Request(
                url, data=data, headers=headers,
                method="POST" if payload is not None else "GET")
            with urllib.request.urlopen(request, timeout=timeout) as response:
                body = response.read()
            return json.loads(body.decode("utf-8"))
        except urllib.error.HTTPError as exc:
            last = exc
            if exc.code in (429, 500, 502, 503, 504):
                if exc.code == 500:
                    last = RuntimeError(
                        f"{url}: HTTP 500 (the service may be down)")
                time.sleep(2.0 * (2 ** attempt))
                continue
            raise RuntimeError(f"{url}: HTTP {exc.code}") from exc
        except (urllib.error.URLError, TimeoutError, OSError,
                UnicodeDecodeError, json.JSONDecodeError) as exc:
            last = exc
            time.sleep(2.0 * (2 ** attempt))
    raise RuntimeError(f"{url} failed after {RETRIES} attempts: {last}")


def _cache_read(path: Path):
    if not path.is_file():
        return None
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return None


def _cache_write(path: Path, value) -> None:
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(value, ensure_ascii=False), encoding="utf-8")
    except OSError:
        pass  # cache is best-effort; never fail a query over a full ramdisk


def _normalise_loogle(payload, limit: int) -> list[dict]:
    hits = payload.get("hits") if isinstance(payload, dict) else None
    out = []
    for hit in hits or []:
        if not isinstance(hit, dict):
            continue
        out.append({
            "source": "loogle",
            "name": hit.get("name") or "",
            "signature": hit.get("type") or "",
            "module": hit.get("module") or "",
            "doc": hit.get("doc"),
        })
        if len(out) >= limit:
            break
    return out


def _normalise_leansearch(payload, limit: int) -> list[dict]:
    out = []
    # The API answers a list of result lists (one per query in the list).
    groups = payload if isinstance(payload, list) else [payload]
    for group in groups:
        items = group if isinstance(group, list) else [group]
        for item in items:
            result = item.get("result") if isinstance(item, dict) else None
            if not isinstance(result, dict):
                result = item if isinstance(item, dict) else None
            if result is None:
                continue
            name = result.get("name") or ""
            if isinstance(name, list):
                name = ".".join(str(x) for x in name)
            module = result.get("module_name") or ""
            if isinstance(module, list):
                module = ".".join(str(x) for x in module)
            out.append({
                "source": "leansearch",
                "name": name,
                "signature": result.get("signature") or "",
                "module": module,
                "doc": result.get("informal_name"),
            })
            if len(out) >= limit:
                return out
    return out


def query_loogle(query: str, limit: int = 10, cache_dir=None,
                 fetch=None) -> list[dict]:
    """Search loogle; cached; raises RuntimeError only on a hard failure."""
    path = cache_path("loogle", query, cache_dir)
    cached = _cache_read(path)
    if cached is None:
        url = f"{LOOGLE_URL}?q={urllib.parse.quote(query)}"
        payload = (fetch or _http_json)(url)
        _cache_write(path, payload)
    else:
        payload = cached
    return _normalise_loogle(payload, limit)


def query_leansearch(query: str, limit: int = 10, cache_dir=None,
                     fetch=None) -> list[dict]:
    """Natural-language search on leansearch.net; cached and rate limited."""
    path = cache_path("leansearch", query, cache_dir)
    cached = _cache_read(path)
    if cached is None:
        payload = (fetch or _http_json)(
            LEANSEARCH_URL,
            payload={"query": [query], "num_results": int(limit)},
        )
        _cache_write(path, payload)
    else:
        payload = cached
    return _normalise_leansearch(payload, limit)


def _normalise_premise_search(payload, limit: int) -> list[dict]:
    """Best-effort normalisation of the premise-search.com response."""
    entries = payload
    if isinstance(payload, dict):
        entries = (payload.get("results") or payload.get("hits")
                   or payload.get("data") or [])
    if not isinstance(entries, list):
        return []
    out = []
    for item in entries:
        if isinstance(item, dict):
            name = item.get("name") or item.get("declaration") or ""
            if isinstance(name, list):
                name = ".".join(str(x) for x in name)
            module = item.get("module") or item.get("module_name") or ""
            if isinstance(module, list):
                module = ".".join(str(x) for x in module)
            out.append({
                "source": "premise_search",
                "name": name,
                "signature": item.get("signature") or item.get("type") or "",
                "module": module,
                "doc": item.get("doc") or item.get("informal_name"),
            })
        elif isinstance(item, str):
            out.append({"source": "premise_search", "name": item,
                        "signature": "", "module": "", "doc": None})
        if len(out) >= limit:
            break
    return out


def query_premise_search(query: str, limit: int = 10, cache_dir=None,
                         fetch=None, timeout: int = 10) -> list[dict]:
    """Best-effort premise-search.com fallback; cached, never fatal."""
    path = cache_path("premise_search", query, cache_dir)
    cached = _cache_read(path)
    if cached is None:
        url = PREMISE_SEARCH_URL.format(query=urllib.parse.quote(query))
        payload = (fetch or _http_json)(url, timeout=timeout)
        _cache_write(path, payload)
    else:
        payload = cached
    return _normalise_premise_search(payload, limit)


def _local_roots(local_root=None) -> list[Path]:
    roots: list[Path] = []
    if local_root is not None:
        roots.append(Path(local_root))
    base = scratch_root() / "api-cache"
    roots.extend([base / "upstream", base / "hf"])
    return [root for root in roots if root.is_dir()]


def search_local(query: str, local_root=None, limit: int = 20,
                 max_files: int = 5000, max_bytes: int = 2_000_000) -> list[dict]:
    """Grep cached Lean/text files for the query tokens (case-insensitive)."""
    terms = [t for t in re.split(r"\s+", query.strip()) if t]
    if not terms:
        return []
    pattern = re.compile("|".join(re.escape(t) for t in terms), re.IGNORECASE)
    out: list[dict] = []
    seen = 0
    for root in _local_roots(local_root):
        for path in sorted(root.rglob("*")):
            if len(out) >= limit or seen >= max_files:
                return out
            if not path.is_file() or path.suffix.lower() not in (
                    ".lean", ".md", ".txt", ".json"):
                continue
            try:
                if path.stat().st_size > max_bytes:
                    continue
                text = path.read_text(encoding="utf-8", errors="replace")
            except OSError:
                continue
            seen += 1
            for lineno, line in enumerate(text.splitlines(), 1):
                if pattern.search(line):
                    out.append({
                        "source": "local",
                        "name": path.name,
                        "signature": line.strip()[:300],
                        "module": str(path),
                        "line": lineno,
                        "doc": None,
                    })
                    if len(out) >= limit:
                        return out
                    break
    return out


def source_comment(github_url: str) -> str:
    """Mandatory provenance comment for LTS-Wiki-adapted material."""
    return f"-- Source: {github_url} (via LTS Wiki)"


def search(query: str, sources=SOURCES, limit: int = 10, cache_dir=None,
           local_root=None, fetchers=None, fallback: bool = True) -> dict:
    """Query several premise sources; never raises for a source failure.

    Returns ``{"query", "results", "errors"}`` where ``errors`` maps a source
    to its failure message (rate limit, service down, ...). When the primary
    sources return nothing, ``FALLBACK_SOURCES`` (premise-search.com) are
    tried best-effort unless ``fallback`` is false or already requested.
    """
    fetchers = fetchers or {}
    results: list[dict] = []
    errors: dict[str, str] = {}

    def attempt(source: str) -> None:
        try:
            if source == "loogle":
                found = query_loogle(query, limit, cache_dir,
                                     fetch=fetchers.get("loogle"))
            elif source == "leansearch":
                found = query_leansearch(query, limit, cache_dir,
                                         fetch=fetchers.get("leansearch"))
            elif source == "premise_search":
                found = query_premise_search(query, limit, cache_dir,
                                             fetch=fetchers.get("premise_search"))
            elif source == "local":
                found = search_local(query, local_root, limit)
            else:
                raise ValueError(f"unknown premise source: {source!r}")
        except (RuntimeError, ValueError) as exc:
            errors[source] = str(exc)
            return
        results.extend(found)

    for source in sources:
        attempt(source)
    if fallback and not results:
        for source in FALLBACK_SOURCES:
            if source not in sources:
                attempt(source)
    return {"query": query, "results": results, "errors": errors}


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(
        description="Retrieve Mathlib premises for a prover (loogle / "
                    "leansearch / premise_search fallback / local cache).")
    parser.add_argument("query", help="lemma name, type pattern or prose")
    parser.add_argument("--source", action="append",
                        choices=SOURCES + FALLBACK_SOURCES,
                        default=None, help="repeatable (default: all primary)")
    parser.add_argument("--no-fallback", action="store_true",
                        help="do not try premise-search.com when empty")
    parser.add_argument("--limit", type=int, default=10)
    parser.add_argument("--cache-dir", default=None)
    parser.add_argument("--local-root", default=None)
    parser.add_argument("--json", action="store_true",
                        help="print the full result object as JSON")
    args = parser.parse_args(argv)
    sources = tuple(args.source) if args.source else SOURCES
    outcome = search(args.query, sources=sources, limit=args.limit,
                     cache_dir=args.cache_dir, local_root=args.local_root,
                     fallback=not args.no_fallback and args.source is None)
    if args.json:
        print(json.dumps(outcome, indent=2, ensure_ascii=False))
        return 0
    for error_source, message in outcome["errors"].items():
        print(f"warning: {error_source}: {message}", file=sys.stderr)
    for hit in outcome["results"]:
        location = hit.get("module") or ""
        if hit.get("line"):
            location += f":{hit['line']}"
        print(f"[{hit['source']}] {hit['name']}  {hit.get('signature') or ''}")
        if location:
            print(f"    {location}")
    if not outcome["results"]:
        print("(no premises found)", file=sys.stderr)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
