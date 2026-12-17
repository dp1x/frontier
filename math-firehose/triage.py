"""Target triage and anti-slop filter for the Phase 7 math firehose.

Read-only client for ``GET /api/problems`` on lefttosolve.com plus a
deterministic classifier that sorts problems into queues. This module never
takes a desk lease (it never calls ``/api/desk/next``) and is importable
without side effects: importing it performs no network or file I/O.

Queues (checked in this order, first match wins):

1. ``rejected_kind`` -- ``kind`` (normalised: stripped, lower-cased) is
   ``physics`` or ``biology``. This firehose only works on mathematics.
2. ``human_review_placeholder`` -- a placeholder-answer trap: the statement
   text contains ``sorry`` *and* a placeholder indicator is present
   (a decl/id/name containing ``.answer``, a truthy placeholder flag, or the
   text ``defined as sorry`` / ``placeholder`` / ``.answer``). Such problems
   (e.g. ``erdos_142.answer`` defined as ``sorry`` upstream) cannot be proved
   until a human supplies the explicit answer value. Skipped when the caller
   passes ``include_placeholders=True``.
3. ``queue0_warmup`` -- ``kind`` is ``warmup``.
4. ``queue1_counterexample`` -- kind/status/tags/text indicate the problem is
   falsifiable or decidable (keywords: falsifiable, decidable,
   counterexample / counter-example, disprovable, disproof, refutable), or a
   truthy ``decidable``/``falsifiable`` flag is set.
5. ``queue2_prover`` -- everything else (open / step / known / reduction and
   unspecified kinds): the default prover queue.

Only fields actually present are consulted (via ``dict.get`` with defaults);
text heuristics search the problem's own string values. No API fields are
invented.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import sys
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

__all__ = ["fetch_problems", "classify", "classify_lane", "build_lanes",
           "triage", "cache_path_for", "main"]

QUEUES = (
    "queue0_warmup",
    "queue1_counterexample",
    "queue2_prover",
    "human_review_placeholder",
    "rejected_kind",
)

# Phase 8 lanes (build_lanes). Distinct from the Phase 7 queues above:
#   known     -- solved-in-literature / warmup statements (fast OMA.solution)
#   steps     -- open reduction steps and frontier nodes
#   cex_smart -- detail-verified falsifiable/decidable targets for search
LANES = ("known", "steps", "cex_smart")

# Bounds already cleared in the literature (or by earlier firehose runs):
# a searcher must start above them rather than repeat cleared work.
KNOWN_BOUNDS = {
    "Erdos64.erdos_64": (
        "general n <= 19 and cubic-bipartite n <= 58 already cleared in "
        "literature; target n >= 20 structured/SAT search"
    ),
    "Erdos19.erdos_19": (
        "formalization only: decidable statement, no counterexample search"
    ),
}

# Curated lane overrides for detail-verified ids.
LANE_OVERRIDES = {
    "Erdos19.erdos_19": ("steps", "formalization only"),
}

_REJECTED_KINDS = {"physics", "biology"}

# Fields whose text is searched for the word "sorry" (statement-like text).
# If none of these are present, all string values are searched instead.
_STATEMENT_FIELDS = ("statement", "file", "body", "lean", "code", "skeleton",
                     "text", "description")

# Identifier-ish fields inspected for a ".answer" placeholder declaration.
_IDENT_FIELDS = ("decl", "declaration", "lean_decl", "name", "id",
                 "problem_id", "answer_decl")

_PLACEHOLDER_FLAG_FIELDS = ("placeholder", "is_placeholder", "has_placeholder",
                            "placeholder_answer")

_FALSIFIABLE_KEYWORDS = ("falsifiable", "decidable", "counterexample",
                         "counter-example", "disprovable", "disproof",
                         "refutable")
_TRUE_STRINGS = {"true", "yes", "1"}


def _params_hash(params) -> str:
    """Stable short hash of a params dict (key order independent)."""
    canonical = json.dumps(params or {}, sort_keys=True,
                           separators=(",", ":"), ensure_ascii=True,
                           default=str)
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()[:16]


def cache_path_for(params, cache_dir=None) -> Path:
    """Return the cache file path for ``params`` (pure: creates nothing).

    ``cache_dir`` may be the firehose root (``$FIREHOSE_SCRATCH``, default
    ``R:\\firehose``) -- the file then lives in its ``api-cache`` subdirectory
    -- or an ``api-cache`` directory itself, which is used as-is.
    The file name is ``problems-<first 16 hex chars of sha256 of the sorted
    JSON encoding of params>.json``.
    """
    if cache_dir is None:
        base = Path(os.environ.get("FIREHOSE_SCRATCH") or r"R:\firehose")
    else:
        base = Path(cache_dir)
    api_cache = base if base.name.lower() == "api-cache" else base / "api-cache"
    return api_cache / f"problems-{_params_hash(params)}.json"


def fetch_problems(base_url="https://lefttosolve.com", kind=None, limit=20,
                   offset=0, query=None, cache_dir=None):
    """GET ``/api/problems`` and return the parsed JSON (dict or list).

    The raw response body is cached at ``cache_path_for(params, cache_dir)``
    before parsing. Raises ``RuntimeError`` with a clear message on HTTP
    failure, network failure, invalid JSON, an unexpected top-level JSON
    type, or cache-write failure -- never a silent empty result.
    """
    base = str(base_url).rstrip("/")
    request_params = {
        "base_url": base,
        "q": query or "",
        "kind": kind or "",
        "source": "",
        "field": "",
        "sort": "",
        "limit": int(limit),
        "offset": int(offset),
    }
    query_string = urllib.parse.urlencode({
        "q": request_params["q"],
        "kind": request_params["kind"],
        "source": "",
        "field": "",
        "sort": "",
        "limit": request_params["limit"],
        "offset": request_params["offset"],
    })
    url = f"{base}/api/problems?{query_string}"
    path = cache_path_for(request_params, cache_dir)

    request = urllib.request.Request(
        url,
        headers={
            "User-Agent": "math-firehose-triage/1.0",
            "Accept": "application/json",
        },
        method="GET",
    )
    try:
        with urllib.request.urlopen(request, timeout=30) as response:
            body = response.read()
    except urllib.error.HTTPError as exc:
        raise RuntimeError(
            f"GET {url} failed: HTTP {exc.code} {exc.reason}") from exc
    except (urllib.error.URLError, TimeoutError, OSError) as exc:
        raise RuntimeError(f"GET {url} failed: {exc}") from exc

    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(body)
    except OSError as exc:
        raise RuntimeError(f"failed to write cache file {path}: {exc}") from exc

    try:
        parsed = json.loads(body.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise RuntimeError(f"GET {url} returned invalid JSON: {exc}") from exc
    if not isinstance(parsed, (dict, list)):
        raise RuntimeError(
            f"GET {url} returned unexpected JSON type "
            f"{type(parsed).__name__} (expected object or array)")
    return parsed


def _normalised_kind(problem) -> str:
    return str(problem.get("kind") or "").strip().lower()


def _iter_strings(value):
    """Yield every string inside a dict/list/tuple/set/scalar value."""
    if isinstance(value, str):
        yield value
    elif isinstance(value, dict):
        for item in value.values():
            yield from _iter_strings(item)
    elif isinstance(value, (list, tuple, set)):
        for item in value:
            yield from _iter_strings(item)


def _text_blob(problem) -> str:
    return "\n".join(_iter_strings(problem)).lower()


def _truthy_flag(value) -> bool:
    return value is True or (isinstance(value, str)
                             and value.strip().lower() in _TRUE_STRINGS)


def _is_placeholder_trap(problem) -> bool:
    """True if a ``sorry`` in the statement text coincides with a placeholder
    indicator (.answer decl/id/name, placeholder flag, or the phrases
    'defined as sorry' / 'placeholder' / '.answer' in the searched text)."""
    statement_text = "\n".join(
        problem[field] for field in _STATEMENT_FIELDS
        if isinstance(problem.get(field), str)).lower()
    blob = _text_blob(problem)
    searched = statement_text if statement_text else blob
    if "sorry" not in searched:
        return False
    for field in _PLACEHOLDER_FLAG_FIELDS:
        if _truthy_flag(problem.get(field)):
            return True
    for field in _IDENT_FIELDS:
        value = problem.get(field)
        if isinstance(value, str) and ".answer" in value.lower():
            return True
    if ".answer" in searched or ".answer" in blob:
        return True
    return "defined as sorry" in searched or "placeholder" in searched


def _falsifiable_triggers(problem, kind_norm):
    """Human-readable triggers indicating falsifiable/decidable, if any."""
    triggers = []
    if "counterexample" in kind_norm or "counter-example" in kind_norm \
            or "disprov" in kind_norm:
        triggers.append(f"kind {kind_norm!r}")
    status = str(problem.get("status") or "").strip().lower()
    for keyword in _FALSIFIABLE_KEYWORDS:
        if keyword in status:
            triggers.append(f"status contains {keyword!r}")
    tags_raw = problem.get("tags")
    if isinstance(tags_raw, (list, tuple, set)):
        tags_text = "\n".join(_iter_strings(list(tags_raw))).lower()
    elif isinstance(tags_raw, str):
        tags_text = tags_raw.lower()
    else:
        tags_text = ""
    for keyword in _FALSIFIABLE_KEYWORDS:
        if keyword in tags_text:
            triggers.append(f"tag contains {keyword!r}")
    for field in ("decidable", "falsifiable"):
        if _truthy_flag(problem.get(field)):
            triggers.append(f"{field} flag is true")
    blob = _text_blob(problem)
    for keyword in _FALSIFIABLE_KEYWORDS:
        if keyword in blob:
            triggers.append(f"text contains {keyword!r}")
            break
    return triggers


def classify(problem, include_placeholders=False):
    """Classify one problem dict -> ``(queue, reason)``.

    Queue precedence: rejected_kind, human_review_placeholder (unless
    ``include_placeholders``), queue0_warmup, queue1_counterexample,
    queue2_prover (default).
    """
    if not isinstance(problem, dict):
        raise TypeError(f"problem must be a dict, got {type(problem).__name__}")
    kind_norm = _normalised_kind(problem)

    if kind_norm in _REJECTED_KINDS:
        return ("rejected_kind",
                f"rejected_kind: kind {kind_norm!r} is not mathematics")

    if not include_placeholders and _is_placeholder_trap(problem):
        return ("human_review_placeholder",
                "human_review_placeholder: statement contains 'sorry' with a "
                "placeholder indicator (.answer decl, placeholder flag, or "
                "'defined as sorry'/'placeholder' text)")

    if kind_norm == "warmup":
        return ("queue0_warmup", "queue0_warmup: kind 'warmup'")

    triggers = _falsifiable_triggers(problem, kind_norm)
    if triggers:
        return ("queue1_counterexample",
                "queue1_counterexample: falsifiable/decidable indicator ("
                + "; ".join(triggers) + ")")

    return ("queue2_prover",
            f"queue2_prover: default prover candidate for kind "
            f"{kind_norm or '(unspecified)'!r}")


def _cached_detail(problem_id):
    """Load a cached problem detail from the firehose API cache, if any."""
    base = Path(os.environ.get("FIREHOSE_SCRATCH") or r"R:\firehose")
    path = base / "api-cache" / f"problem-{problem_id}.json"
    if not path.is_file():
        return {}
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return {}
    return data if isinstance(data, dict) else {}


def _merged(problem, detail):
    """Problem fields overlaid with non-empty detail fields (detail wins)."""
    merged = dict(problem)
    for key, value in (detail or {}).items():
        if value not in (None, "", [], {}):
            merged[key] = value
    return merged


def classify_lane(problem, detail=None):
    """Classify one problem into a Phase 8 lane -> ``(lane, reason)`` or None.

    Excludes physics/biology kinds, ``sorry``-placeholder traps and
    already-solved problems (a truthy ``solution``). ``known`` covers
    solved-in-literature states and warmup targets, ``steps`` covers
    reductions/steps, ``cex_smart`` covers detail-verified
    falsifiable/decidable targets (known bounds recorded in the reason).
    """
    if not isinstance(problem, dict):
        return None
    merged = _merged(problem, detail)
    pid = _problem_id(merged)
    if pid is None:
        return None
    if _normalised_kind(merged) in _REJECTED_KINDS:
        return None
    if _is_placeholder_trap(merged):
        return None
    if merged.get("solution"):
        return None
    override = LANE_OVERRIDES.get(str(pid))
    if override:
        lane, note = override
        return lane, f"curated: {note}"
    kind_norm = _normalised_kind(merged)
    state = str(merged.get("erdosState") or "").strip().lower()
    if (
        state in ("falsifiable", "decidable")
        or _truthy_flag(merged.get("falsifiable"))
        or _truthy_flag(merged.get("decidable"))
    ):
        reason = f"cex_smart: erdosState={state or 'flag'}"
        bounds = KNOWN_BOUNDS.get(str(pid))
        if bounds:
            reason += f"; known bounds: {bounds}"
        return "cex_smart", reason
    if kind_norm in ("known", "warmup") or re.match(
        r"(proved|disproved|solved)\b", state
    ):
        return "known", f"known: kind={kind_norm or '?'} erdosState={state or '?'}"
    steps = merged.get("steps")
    if (
        kind_norm == "step"
        or merged.get("reduction")
        or merged.get("parent")
        or (isinstance(steps, list) and steps)
    ):
        count = len(steps) if isinstance(steps, list) else 0
        return (
            "steps",
            f"steps: kind={kind_norm or '?'} "
            f"reduction={merged.get('reduction') or ''} steps={count}",
        )
    return None


def build_lanes(problems, details=None):
    """Sort problems into the three Phase 8 lanes.

    ``details`` maps problem id -> detail dict (see oma_fetch). Returns
    ``{"known": [...], "steps": [...], "cex_smart": [...]}`` with entries
    ``{id, kind, title, reason, erdosState, bounds}``; problems matching no
    lane are dropped (an unclassified problem is not a target).
    """
    details = details or {}
    lanes = {lane: [] for lane in LANES}
    for problem in _extract_problems(problems):
        if not isinstance(problem, dict):
            continue
        pid = _problem_id(problem)
        detail = details.get(str(pid)) if pid is not None else None
        if detail is None and pid is not None:
            detail = _cached_detail(pid)
        classified = classify_lane(problem, detail)
        if classified is None:
            continue
        lane, reason = classified
        merged = _merged(problem, detail)
        title_raw = merged.get("title") or merged.get("name") or ""
        lanes[lane].append(
            {
                "id": pid,
                "kind": str(merged.get("kind") or ""),
                "title": title_raw if isinstance(title_raw, str) else str(title_raw),
                "reason": reason,
                "erdosState": merged.get("erdosState"),
                "bounds": KNOWN_BOUNDS.get(str(pid)),
            }
        )
    return lanes


def _extract_problems(parsed):
    """Normalise a fetched/loaded payload to a list of problem dicts.

    Accepts a list, a dict wrapping the list under ``problems``/``items``/
    ``results``/``data``/``records`` (one level of nesting allowed inside
    ``data``), or a single problem dict (has ``id``/``problem_id``).
    Raises ``ValueError`` on any other shape rather than guessing.
    """
    if isinstance(parsed, list):
        return parsed
    if isinstance(parsed, dict):
        for key in ("problems", "items", "results", "data", "records"):
            value = parsed.get(key)
            if isinstance(value, list):
                return value
            if isinstance(value, dict):
                return _extract_problems(value)
        if parsed.get("id") is not None or parsed.get("problem_id") is not None:
            return [parsed]
        raise ValueError(
            "unexpected problems payload: dict has no problems/items/"
            f"results/data/records list (keys: {sorted(str(k) for k in parsed)})")
    raise ValueError(f"unexpected problems payload type: {type(parsed).__name__}")


def _problem_id(problem):
    for key in ("id", "problem_id"):
        value = problem.get(key)
        if value is not None and str(value) != "":
            return value
    return None


def triage(problems, include_placeholders=False):
    """Sort ``problems`` (list, or dict wrapping a list) into queues.

    Returns a dict with keys ``queue0_warmup``, ``queue1_counterexample``,
    ``queue2_prover``, ``human_review_placeholder``, ``rejected_kind``, each
    a list of ``{"id", "kind", "title", "reason"}`` in input order. Entries
    with no id (or non-dict entries) go to ``rejected_kind`` with reason
    starting ``missing_id``.
    """
    result = {queue: [] for queue in QUEUES}
    for problem in _extract_problems(problems):
        if not isinstance(problem, dict):
            result["rejected_kind"].append({
                "id": None, "kind": "", "title": "",
                "reason": f"missing_id: entry is not a dict "
                          f"({type(problem).__name__})"})
            continue
        kind_raw = problem.get("kind")
        kind_entry = "" if kind_raw is None else str(kind_raw)
        title_raw = problem.get("title") or problem.get("name") or ""
        title_entry = title_raw if isinstance(title_raw, str) else str(title_raw)
        pid = _problem_id(problem)
        if pid is None:
            result["rejected_kind"].append({
                "id": None, "kind": kind_entry, "title": title_entry,
                "reason": "missing_id: no 'id' or 'problem_id' field"})
            continue
        queue, reason = classify(problem, include_placeholders=include_placeholders)
        result[queue].append({
            "id": pid, "kind": kind_entry, "title": title_entry,
            "reason": reason})
    return result


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(
        description="Fetch lefttosolve.com problems and triage them into queues.")
    parser.add_argument("--kind", default=None, help="problem kind filter")
    parser.add_argument("--limit", type=int, default=20)
    parser.add_argument("--offset", type=int, default=0)
    parser.add_argument("--q", dest="query", default=None, help="search text (API q=)")
    parser.add_argument("--include-placeholders", action="store_true",
                        help="do not divert placeholder-answer traps to human review")
    parser.add_argument("--out", default=None, help="write JSON output to PATH")
    parser.add_argument("--offline", default=None,
                        help="load problems from CACHE.json instead of fetching")
    parser.add_argument("--lanes-out", default=None, metavar="DIR",
                        help="write the three Phase 8 lanes under DIR")
    parser.add_argument("--fetch-details", action="store_true",
                        help="fetch per-problem details for lanes "
                             "(rate-limited, cached on the firehose scratch disk)")
    args = parser.parse_args(argv)
    if args.limit < 0 or args.offset < 0:
        parser.error("--limit and --offset must be non-negative")

    if args.offline:
        try:
            parsed = json.loads(Path(args.offline).read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exc:
            print(str(exc) if isinstance(exc, OSError) else f"{args.offline}: {exc}",
                  file=sys.stderr)
            return 3
    else:
        try:
            parsed = fetch_problems(kind=args.kind, limit=args.limit,
                                    offset=args.offset, query=args.query)
        except (RuntimeError, urllib.error.URLError, OSError, ValueError) as exc:
            print(str(exc), file=sys.stderr)
            return 3

    try:
        result = triage(parsed, include_placeholders=args.include_placeholders)
    except ValueError as exc:
        print(str(exc), file=sys.stderr)
        return 3

    if args.lanes_out:
        details = {}
        if args.fetch_details:
            from oma_fetch import fetch_problem_detail
            for problem in _extract_problems(parsed):
                pid = _problem_id(problem) if isinstance(problem, dict) else None
                if pid is None:
                    continue
                try:
                    details[str(pid)] = fetch_problem_detail(str(pid))
                except RuntimeError as exc:
                    print(f"detail {pid}: {exc}", file=sys.stderr)
        lanes = build_lanes(parsed, details)
        out_dir = Path(args.lanes_out)
        out_dir.mkdir(parents=True, exist_ok=True)
        for lane, entries in lanes.items():
            path = out_dir / f"{lane}.json"
            path.write_text(
                json.dumps(entries, indent=2, ensure_ascii=False) + "\n",
                encoding="utf-8",
            )
            print(f"{lane}: {len(entries)} target(s) -> {path}")
        if not args.out:
            return 0

    output = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
    if args.out:
        try:
            out_path = Path(args.out)
            if out_path.parent and str(out_path.parent) not in ("", "."):
                out_path.parent.mkdir(parents=True, exist_ok=True)
            out_path.write_text(output, encoding="utf-8")
        except OSError as exc:
            print(str(exc), file=sys.stderr)
            return 3
    else:
        print(output, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
