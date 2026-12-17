"""Rate-limited fetch layer for OMA / Left-to-Solve material.

Everything fetched here is cached on the firehose scratch disk
(``$FIREHOSE_SCRATCH``, default ``R:\\firehose``) and never committed.
Order of preference for OMA submission files:

1. the local cache (``api-cache/upstream/<kind>/<name>.lean``);
2. HuggingFace datasets ``Left-To-Solve/open-problems`` and
   ``Left-To-Solve/lean-proofs``: the file at its expected path, else the
   first sibling whose basename matches (the dataset layout is discovered
   from the HF API, never assumed);
3. ``raw.githubusercontent.com`` of ``lefttosolve2/open-math-agents`` with
   exponential backoff on HTTP 429/5xx (honouring ``Retry-After``).

Python 3.11 standard library only.
"""

from __future__ import annotations

import json
import os
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

GITHUB_RAW = "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main"
HF_DATASETS = ("Left-To-Solve/open-problems", "Left-To-Solve/lean-proofs")
HF_RESOLVE = "https://huggingface.co/datasets/{dataset}/resolve/main/{path}"
HF_API = "https://huggingface.co/api/datasets/{dataset}"
USER_AGENT = "math-firehose-phase8/1.0"
RETRIES = 4


def scratch_root() -> Path:
    """The volatile scratch root (never C:)."""
    return Path(os.environ.get("FIREHOSE_SCRATCH") or r"R:\firehose")


def cache_dir(*parts: str) -> Path:
    """A directory under the scratch cache, created on demand."""
    path = scratch_root().joinpath("api-cache", *parts)
    path.mkdir(parents=True, exist_ok=True)
    return path


def _cached(dest: Path) -> bytes | None:
    if dest.is_file() and dest.stat().st_size > 0:
        return dest.read_bytes()
    return None


def fetch_url(
    url: str,
    dest: Path,
    retries: int = RETRIES,
    timeout: int = 30,
) -> bytes:
    """GET ``url`` into ``dest`` (cache first), with exponential backoff.

    Retries HTTP 429/5xx and transient network errors; honours Retry-After.
    Raises FileNotFoundError on 404 and RuntimeError after the last retry.
    """
    cached = _cached(dest)
    if cached is not None:
        return cached
    last: Exception | None = None
    for attempt in range(retries):
        try:
            request = urllib.request.Request(
                url, headers={"User-Agent": USER_AGENT}
            )
            with urllib.request.urlopen(request, timeout=timeout) as response:
                body = response.read()
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(body)
            return body
        except urllib.error.HTTPError as exc:
            if exc.code == 404:
                raise FileNotFoundError(url) from exc
            last = exc
            if exc.code not in (429, 500, 502, 503, 504):
                raise RuntimeError(f"GET {url}: HTTP {exc.code}") from exc
            retry_after = exc.headers.get("Retry-After") if exc.headers else None
            delay = float(retry_after) if retry_after and retry_after.isdigit() else 2.0 * (2**attempt)
            time.sleep(min(delay, 60.0))
        except (urllib.error.URLError, TimeoutError, OSError) as exc:
            last = exc
            time.sleep(2.0 * (2**attempt))
    raise RuntimeError(f"GET {url} failed after {retries} attempts: {last}")


def hf_siblings(dataset: str, timeout: int = 30) -> list[str]:
    """File paths of a HuggingFace dataset (cached under api-cache/hf/)."""
    dest = cache_dir("hf") / (dataset.replace("/", "__") + ".json")
    try:
        body = fetch_url(HF_API.format(dataset=dataset), dest, timeout=timeout)
    except (RuntimeError, FileNotFoundError):
        return []
    try:
        data = json.loads(body.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError):
        return []
    return [
        str(sibling.get("rfilename"))
        for sibling in data.get("siblings") or []
        if isinstance(sibling, dict) and sibling.get("rfilename")
    ]


def hf_file(
    relative_path: str, basename: str, dest: Path
) -> bytes | None:
    """Fetch a file from the HF datasets, by exact path or by basename."""
    for dataset in HF_DATASETS:
        paths = [relative_path]
        for sibling in hf_siblings(dataset):
            if sibling.rsplit("/", 1)[-1] == basename and sibling not in paths:
                paths.append(sibling)
        for path in paths:
            try:
                return fetch_url(
                    HF_RESOLVE.format(dataset=dataset, path=path), dest
                )
            except FileNotFoundError:
                continue
            except RuntimeError:
                continue
    return None


def fetch_oma_file(kind: str, name: str) -> Path:
    """Fetch ``<kind>/<name>.lean`` (kind: statements or reductions).

    Returns the cached local path. Raises RuntimeError when neither
    HuggingFace nor GitHub has it.
    """
    if kind not in ("statements", "reductions"):
        raise ValueError(f"kind must be statements or reductions, got {kind!r}")
    relative = f"{kind}/{name}.lean"
    dest = cache_dir("upstream", kind) / f"{name}.lean"
    if _cached(dest) is not None:
        return dest
    if hf_file(relative, f"{name}.lean", dest) is not None:
        return dest
    try:
        fetch_url(f"{GITHUB_RAW}/{relative}", dest)
    except FileNotFoundError as exc:
        raise RuntimeError(f"{relative} not found on HuggingFace or GitHub") from exc
    return dest


def fetch_problem_detail(
    problem_id: str, base_url: str = "https://lefttosolve.com"
) -> dict:
    """Fetch one problem's detail JSON, cached at api-cache/problem-<id>.json.

    Tries the local cache, then ``/api/problem/<id>``, then the list endpoint
    filtered by the id (``/api/problems?q=<id>``) and picks the exact match.
    Falls back to the HuggingFace open-problems dataset by basename. Raises
    RuntimeError when nothing has the problem.
    """
    dest = cache_dir() / f"problem-{problem_id}.json"
    cached = _cached(dest)
    if cached is not None:
        return json.loads(cached.decode("utf-8"))
    base = base_url.rstrip("/")
    quoted = urllib.parse.quote(problem_id, safe="")
    errors: list[str] = []
    for url in (
        f"{base}/api/problem/{quoted}",
        f"{base}/api/problems?q={quoted}&limit=5",
    ):
        try:
            body = fetch_url(url, dest)
        except (RuntimeError, FileNotFoundError) as exc:
            errors.append(str(exc)[:200])
            continue
        data = json.loads(body.decode("utf-8"))
        if isinstance(data, dict) and data.get("id") == problem_id:
            return data
        items = data.get("items") if isinstance(data, dict) else data
        if isinstance(items, list):
            for item in items:
                if isinstance(item, dict) and item.get("id") == problem_id:
                    dest.write_text(json.dumps(item), encoding="utf-8")
                    return item
        errors.append(f"{url}: no exact id match")
    if hf_file(
        f"problems/{problem_id}.json", f"{problem_id}.json", dest
    ) is not None:
        return json.loads(dest.read_text(encoding="utf-8"))
    raise RuntimeError(
        f"could not fetch detail for {problem_id}: " + "; ".join(errors)
    )
