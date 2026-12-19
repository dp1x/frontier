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
           "triage", "cache_path_for", "DedupIndex", "load_solved_payload",
           "load_open_pr_payload", "match_open_pr", "fc_file_for_id",
           "declaration_has_sorry", "apply_dedup", "load_dedup_index",
           "prioritise_known", "tractability_features", "tractability_score",
           "rank_tractable", "main"]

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


# ---------------------------------------------------------------------------
# Step 0 dedup gate (Phase 9)
# ---------------------------------------------------------------------------
#
# A candidate is dropped when its id already appears in
# ``GET https://lefttosolve.com/api/solved``, in an open pull request of
# ``lefttosolve2/open-math-agents``, or when the declaration in
# ``google-deepmind/formal-conjectures`` ``main`` no longer contains ``sorry``.
# The gate is pure: callers load/cache the upstream payloads and pass them in
# (see ``DedupIndex``); no network I/O happens here.

DEDUP_SOURCES = ("api_solved", "open_pr", "formal_conjectures_main",
                 "hf_dataset")
DEDUP_KEEP = "keep"
# Upstream state for a target that has already been proved somewhere.
DEDUP_ALREADY_SOLVED = "already_solved_upstream"


def load_solved_payload(payload) -> set[str]:
    """Solved problem ids from a ``/api/solved`` payload (or bare list)."""
    entries = payload.get("solved") if isinstance(payload, dict) else payload
    if not isinstance(entries, list):
        raise ValueError(
            "solved payload must be a list or an object with a 'solved' list")
    ids = set()
    for entry in entries:
        if isinstance(entry, dict):
            pid = entry.get("problem_id") or entry.get("id")
            if pid is not None and str(pid) != "":
                ids.add(str(pid))
    return ids


def load_open_pr_payload(payload) -> list[dict]:
    """Normalise open PRs to ``[{"number", "title", "headRefName"}]``."""
    if not isinstance(payload, list):
        raise ValueError("open PR payload must be a list")
    prs = []
    for entry in payload:
        if not isinstance(entry, dict):
            continue
        prs.append({
            "number": entry.get("number"),
            "title": str(entry.get("title") or ""),
            "headRefName": str(entry.get("headRefName") or ""),
        })
    return prs


def match_open_pr(problem_id, prs) -> dict | None:
    """First open PR whose title or branch contains ``problem_id``."""
    needle = str(problem_id)
    if not needle:
        return None
    for pr in prs or []:
        haystack = f"{pr.get('title') or ''}\n{pr.get('headRefName') or ''}"
        if needle in haystack:
            return pr
    return None


def fc_file_for_id(problem_id, paths) -> str | None:
    """Best-effort formal-conjectures path for an OMA target id.

    Uses only structural conventions, never the network:
    ``Erdos91.x`` -> ``FormalConjectures/ErdosProblems/91.lean``,
    ``OeisA158110.x`` -> ``FormalConjectures/Oeis/A158110.lean``, then falls
    back to any path whose stem equals the id's first segment. Returns None
    when nothing matches (the caller can pass an explicit mapping).
    """
    head = str(problem_id).split(".", 1)[0]
    if not head:
        return None
    normalised = [str(p).replace("\\", "/") for p in paths or []]
    oeis = re.fullmatch(r"OeisA(\d+)", head)
    if oeis:
        number = oeis.group(1)
        for path in normalised:
            if path.endswith(f"/Oeis/A{number}.lean") \
                    or path.endswith(f"/Oeis/{number}.lean"):
                return path
    match = re.fullmatch(r"([A-Za-z]+?)(\d+)", head)
    if match:
        family, number = match.group(1), match.group(2)
        wanted = f"{family}Problems/{number}.lean"
        for path in normalised:
            if path.endswith("/" + wanted) or path == wanted:
                return path
    for path in normalised:
        stem = path.rsplit("/", 1)[-1].removesuffix(".lean")
        if stem == head:
            return path
    return None


def declaration_span(text: str, decl_name: str) -> tuple[int, int] | None:
    """Line span ``[start, end)`` of a declaration in Lean source, or None.

    Matches the declaration's last name component on a
    ``lemma|theorem|def|instance|abbrev`` line, then extends to the next
    unindented declaration keyword (or EOF).
    """
    last = str(decl_name).split(".")[-1]
    if not last:
        return None
    pattern = re.compile(
        r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
        r"(?:lemma|theorem|def|abbrev|instance)\s+[^\n]*\b"
        + re.escape(last) + r"\b")
    lines = text.splitlines()
    start = None
    for index, line in enumerate(lines):
        if pattern.match(line):
            start = index
            break
    if start is None:
        return None
    end = len(lines)
    stop = re.compile(
        r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?"
        r"(?:lemma|theorem|def|abbrev|instance|namespace|section|end|open)\b")
    for index in range(start + 1, len(lines)):
        line = lines[index]
        if line and not line[0].isspace() and stop.match(line):
            end = index
            break
    return start, end


def declaration_has_sorry(text: str, decl_name: str) -> bool | None:
    """True if the declaration still contains ``sorry``, False if not, None if
    the declaration cannot be located."""
    span = declaration_span(text, decl_name)
    if span is None:
        return None
    body = "\n".join(text.splitlines()[span[0]:span[1]])
    # Ignore comments: a documented `sorry` mention is not a gap.
    body = re.sub(r"/-.*?-/", "", body, flags=re.S)
    body = re.sub(r"--[^\n]*", "", body)
    return re.search(r"\bsorry\b", body) is not None


class DedupIndex:
    """Loaded upstream state used by the Step 0 dedup gate.

    ``solved_ids``: ids from ``/api/solved``.
    ``open_prs``: normalised open PR records (``load_open_pr_payload``).
    ``fc_files``: mapping ``formal-conjectures path -> main-branch source``.
    ``fc_paths``: optional path list when ``fc_files`` is keyed elsewhere.
    ``hf_ids``: optional ids known-present in the HuggingFace datasets.
    ``fc_overrides``: optional ``id -> path`` explicit mapping.
    """

    def __init__(self, solved_ids=(), open_prs=(), fc_files=None,
                 fc_paths=None, hf_ids=(), fc_overrides=None):
        self.solved_ids = {str(x) for x in solved_ids or ()}
        self.open_prs = list(open_prs or ())
        self.fc_files = dict(fc_files or {})
        self.fc_paths = list(fc_paths or self.fc_files.keys())
        self.hf_ids = {str(x) for x in hf_ids or ()}
        self.fc_overrides = dict(fc_overrides or {})

    def fc_path(self, problem_id) -> str | None:
        explicit = self.fc_overrides.get(str(problem_id))
        if explicit:
            return explicit
        return fc_file_for_id(problem_id, self.fc_paths)

    def matches(self, problem_id) -> dict:
        """Every upstream match for ``problem_id`` (all sources, not first)."""
        pid = str(problem_id)
        pr = match_open_pr(pid, self.open_prs)
        fc_state = None
        path = self.fc_path(pid)
        if path is not None and path in self.fc_files:
            has_sorry = declaration_has_sorry(self.fc_files[path], pid)
            fc_state = {True: "still_sorry", False: "proved"}.get(has_sorry)
        return {
            "id": pid,
            "api_solved": pid in self.solved_ids,
            "open_pr": pr,
            "hf_dataset": pid in self.hf_ids,
            "formal_conjectures_main": fc_state,
            "formal_conjectures_path": path,
        }

    def check(self, problem_id) -> tuple[str, str]:
        """Return ``(status, reason)``; status is ``keep`` or a drop source."""
        pid = str(problem_id)
        found = self.matches(pid)
        if found["api_solved"]:
            return "api_solved", f"api_solved: {pid} is in /api/solved"
        pr = found["open_pr"]
        if pr is not None:
            return "open_pr", (
                f"open_pr: matched PR #{pr.get('number')} "
                f"({pr.get('headRefName') or pr.get('title')})")
        if found["hf_dataset"]:
            return "hf_dataset", f"hf_dataset: {pid} is in a Left-To-Solve dataset"
        if found["formal_conjectures_main"] == "proved":
            return ("formal_conjectures_main",
                    f"formal_conjectures_main: {found['formal_conjectures_path']} "
                    f"declaration {pid} no longer contains sorry")
        return DEDUP_KEEP, "keep: not solved upstream, no open PR, still sorry in main"


def apply_dedup(lanes, index: DedupIndex) -> dict:
    """Filter lane entries through ``index``.

    Returns ``{"lanes": {lane: [kept]}, "dropped": [records], "counts": {...}}``.
    Each kept entry gains ``dedup`` (``keep``) and each dropped record keeps
    its lane and reason for the persistent audit trail.
    """
    kept_lanes = {lane: [] for lane in lanes}
    dropped = []
    for lane, entries in lanes.items():
        for entry in entries:
            pid = entry.get("id")
            if pid is None:
                continue
            status, reason = index.check(pid)
            if status == DEDUP_KEEP:
                enriched = dict(entry)
                enriched["dedup"] = DEDUP_KEEP
                kept_lanes[lane].append(enriched)
            else:
                dropped.append({
                    "id": pid,
                    "lane": lane,
                    "status": status,
                    "reason": reason,
                })
    counts = {"kept": sum(len(v) for v in kept_lanes.values()),
              "dropped": len(dropped)}
    for source in DEDUP_SOURCES:
        counts[source] = sum(1 for d in dropped if d["status"] == source)
    return {"lanes": kept_lanes, "dropped": dropped, "counts": counts}


def load_dedup_index(cache_dir=None, fc_overrides=None) -> DedupIndex:
    """Load the Step 0 upstream state cached on the firehose scratch disk.

    Recognised files under ``<cache_dir>/api-cache`` (all optional):
    ``solved.json`` (``/api/solved``), ``oma-open-prs.json`` (gh pr list),
    ``fc-main-paths.json`` (formal-conjectures paths at main) with the file
    contents under ``fc-main/<path>``, and ``hf-ids.json`` (HuggingFace ids).
    Missing files mean "source not fetched": the gate keeps the candidate.
    """
    base = Path(cache_dir) if cache_dir is not None else (
        Path(os.environ.get("FIREHOSE_SCRATCH") or r"R:\firehose") / "api-cache")
    if base.name.lower() != "api-cache":
        base = base / "api-cache"

    def _json(name, default):
        path = base / name
        if not path.is_file():
            return default
        return json.loads(path.read_text(encoding="utf-8"))

    solved = load_solved_payload(_json("solved.json", []))
    prs = load_open_pr_payload(_json("oma-open-prs.json", []))
    fc_paths = [str(p) for p in _json("fc-main-paths.json", [])]
    fc_files = {}
    for rel in fc_paths:
        path = base / "fc-main" / rel
        if path.is_file():
            fc_files[rel] = path.read_text(encoding="utf-8", errors="replace")
    hf_ids = {str(x) for x in _json("hf-ids.json", [])}
    return DedupIndex(
        solved_ids=solved,
        open_prs=prs,
        fc_files=fc_files,
        fc_paths=fc_paths,
        hf_ids=hf_ids,
        fc_overrides=fc_overrides,
    )


def prioritise_known(entries):
    """Order the known lane for unformalized-theorem work.

    ``kind == "known"`` first (genuinely unformalized literature theorems),
    then warmups; inside a kind, shorter titles first as a proxy for concise,
    easier-to-state targets. Stable for equal keys.
    """
    def key(entry):
        kind_rank = 0 if str(entry.get("kind") or "").lower() == "known" else 1
        return (kind_rank, len(str(entry.get("title") or "")))

    return sorted(entries, key=key)


# ---------------------------------------------------------------------------
# ProofNet-style tractability scoring (Phase 10)
# ---------------------------------------------------------------------------
#
# Deterministic, explainable heuristic over the fields the API actually
# provides (title/excerpt/kind/fields/difficulty/level) plus the optional Lean
# statement text. It is a RANKING aid, not a probability: the AUROC ~0.75
# figure from the ProofNet-Verified line of work is an external prior, not
# measured here. The scorer exists to stop the salvo from picking research
# monsters (Hilbert 5, Szemeredi, Tao EDP) over short elementary statements.

# Tokens/imports that suggest a self-contained, elementary formalisation.
ELEMENTARY_TOKENS = (
    "Nat", "Int", "ZMod", "Finset", "Fintype", "Fin ", "List", "Multiset",
    "SimpleGraph", "Bool", "Rat", "Polynomial", "Set.", "Function",
)
# Tokens/imports that historically mean a deep, multi-page library gap.
HEAVY_TOKENS = (
    "AlgebraicGeometry", "CategoryTheory", "MeasureTheory",
    "ProbabilityTheory", "FunctionalAnalysis", "OperatorAlgebra",
    "Condensed", "HomologicalAlgebra", "SpectralSequence", "Sheaf",
    "Scheme", "Manifold", "Smooth", "Locale", "ModelTheory", "SetTheory",
    "Cardinal", "Ordinal", "Etale", "Derived", "Perfectoid", "Adic",
)
# Concrete/finite goal markers: these are the statements automation closes.
CONCRETE_TOKENS = (
    "decide", "Finset", "Fintype", "Fin ", "ZMod", "List.range", "Nat.fib",
    "Nat.factorial", "Nat.Prime", "Nat.gcd", "Nat.ModEq", "Nat.digits",
)
# Words in the title/excerpt that signal finite case checks or inequalities.
EASY_WORDS = (
    "finite", "compute", "calculate", "explicit", "example", "small",
    "monotone", "bound", "lower bound", "upper bound", "digits", "sequence",
    "inequality", "divisib", "parity", "even", "odd", "prime", "gcd",
)
HARD_WORDS = (
    "infinitely many", "asymptotic", "density", "measure", "ergodic",
    "smooth", "manifold", "scheme", "cohomology", "derived", "spectral",
    "probability", "random", "mixing", "entropy", "turing", "consistency",
    "independence", "undecidable", "existence of infinitely",
)
_QUANTIFIER_RE = re.compile(r"[∀∃]|\bforall\b|\bexists\b")
_CONNECTIVE_RE = re.compile(r"[∧∨→↔¬]|\band\b|\bor\b|\bnot\b")
_IMPORT_RE = re.compile(r"(?m)^\s*import\s+(\S+)")


def _statement_text(problem, statement=None) -> str:
    """Best available Lean-ish statement text for feature extraction."""
    if statement:
        return str(statement)
    for key in ("statement", "file", "lean", "code", "skeleton", "text"):
        value = problem.get(key)
        if isinstance(value, str) and value.strip():
            return value
    return str(problem.get("excerpt") or "")


def tractability_features(problem, statement=None) -> dict:
    """Extract the deterministic features the scorer uses (pure)."""
    text = _statement_text(problem, statement)
    title = str(problem.get("title") or problem.get("name") or "")
    excerpt = str(problem.get("excerpt") or "")
    prose = f"{title}\n{excerpt}".lower()
    imports = _IMPORT_RE.findall(text)
    tokens = set(re.findall(r"[A-Za-z_][A-Za-z0-9_.']*", text))
    token_text = " ".join(sorted(tokens))
    elementary = sorted(t for t in ELEMENTARY_TOKENS if t in token_text)
    heavy = sorted(t for t in HEAVY_TOKENS if t in token_text
                   or any(t in imp for imp in imports))
    concrete = sorted(t for t in CONCRETE_TOKENS if t in token_text)
    return {
        "statement_length": len(text),
        "quantifiers": len(_QUANTIFIER_RE.findall(text)),
        "connectives": len(_CONNECTIVE_RE.findall(text)),
        "imports": imports,
        "elementary_hits": elementary,
        "heavy_hits": heavy,
        "concrete_hits": concrete,
        "easy_words": [w for w in EASY_WORDS if w in prose],
        "hard_words": [w for w in HARD_WORDS if w in prose],
        "difficulty": problem.get("difficulty"),
        "level": problem.get("level"),
        "kind": str(problem.get("kind") or "").lower(),
    }


def tractability_score(problem, statement=None) -> dict:
    """Score one target 0..100 (higher = more tractable) with reasons.

    Returns ``{"score", "verdict", "reasons", "rejected", "features"}``.
    ``verdict`` is ``tractable`` (>= 55), ``borderline`` (>= 40) or
    ``reject`` (< 40 or a hard rejection). Hard rejections: placeholder
    ``answer := sorry`` traps and giant statements (> 6000 chars).
    """
    features = tractability_features(problem, statement)
    reasons: list[str] = []
    rejected = False
    score = 45.0

    length = features["statement_length"]
    if length <= 200:
        score += 12
        reasons.append("short statement (<=200 chars) +12")
    elif length <= 500:
        score += 8
        reasons.append("medium statement (<=500 chars) +8")
    elif length <= 1200:
        score += 2
    elif length <= 3000:
        score -= 6
        reasons.append("long statement (>1200 chars) -6")
    elif length <= 6000:
        score -= 14
        reasons.append("very long statement (>3000 chars) -14")
    else:
        rejected = True
        reasons.append("giant statement (>6000 chars): reject")

    ops = features["quantifiers"] * 2 + features["connectives"]
    penalty = min(18, ops)
    score -= penalty
    if penalty:
        reasons.append(f"operator/quantifier load {ops} -{penalty}")

    score += min(9, 3 * len(features["elementary_hits"]))
    if features["elementary_hits"]:
        reasons.append("elementary tokens: "
                       + ", ".join(features["elementary_hits"][:5])
                       + f" +{min(9, 3 * len(features['elementary_hits']))}")

    heavy_penalty = min(30, 6 * len(features["heavy_hits"]))
    score -= heavy_penalty
    if heavy_penalty:
        reasons.append("deep-library tokens: "
                       + ", ".join(features["heavy_hits"][:5])
                       + f" -{heavy_penalty}")

    if features["concrete_hits"]:
        bonus = min(8, 2 * len(features["concrete_hits"]))
        score += bonus
        reasons.append(f"concrete/finite markers +{bonus}")

    easy = min(6, 2 * len(features["easy_words"]))
    hard = min(12, 3 * len(features["hard_words"]))
    score += easy - hard
    if easy:
        reasons.append(f"easy wording +{easy}")
    if hard:
        reasons.append("hard wording (" + ", ".join(features["hard_words"][:3])
                       + f") -{hard}")

    if features["kind"] == "known":
        score += 6
        reasons.append("kind=known (literature proof exists) +6")

    text = _statement_text(problem, statement)
    if re.search(r"\.answer\b", text) or "defined as sorry" in text.lower():
        rejected = True
        reasons.append("placeholder-answer trap: reject")

    score = max(0.0, min(100.0, score))
    if rejected:
        verdict = "reject"
    elif score >= 55:
        verdict = "tractable"
    elif score >= 40:
        verdict = "borderline"
    else:
        verdict = "reject"
    return {"score": round(score, 1), "verdict": verdict,
            "reasons": reasons, "rejected": rejected, "features": features}


def rank_tractable(entries, statements=None, limit=None):
    """Score and sort entries ``{id, kind, title, ...}`` best-first.

    ``statements`` optionally maps id -> Lean statement text. Returns the
    entries enriched with ``tractability`` (the tractability_score dict),
    rejects included at the end so the audit trail is complete.
    """
    statements = statements or {}
    ranked = []
    for entry in entries:
        if not isinstance(entry, dict):
            continue
        pid = str(entry.get("id") or "")
        scored = dict(entry)
        scored["tractability"] = tractability_score(
            entry, statements.get(pid))
        ranked.append(scored)
    order = {"tractable": 0, "borderline": 1, "reject": 2}
    ranked.sort(key=lambda e: (
        order.get(e["tractability"]["verdict"], 3),
        -e["tractability"]["score"],
        len(str(e.get("title") or "")),
        str(e.get("id") or ""),
    ))
    return ranked[:limit] if limit is not None else ranked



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
    parser.add_argument("--dedup", action="store_true",
                        help="apply the Step 0 dedup gate to --lanes-out "
                             "(needs --lanes-out)")
    parser.add_argument("--dedup-cache", default=None, metavar="DIR",
                        help="api-cache directory with solved.json / "
                             "oma-open-prs.json / fc-main-paths.json "
                             "(default: $FIREHOSE_SCRATCH/api-cache)")
    parser.add_argument("--dedup-report", default=None, metavar="PATH",
                        help="write the dedup audit JSON here "
                             "(default: <lanes-out>/dedup-report.json)")
    parser.add_argument("--focus-known", action="store_true",
                        help="order the known lane for unformalized theorems "
                             "(kind=known first, then concise titles)")
    parser.add_argument("--rank-out", default=None, metavar="PATH",
                        help="score every kept lane entry for tractability "
                             "(ProofNet-style) and write the ranked JSON here; "
                             "requires --lanes-out")
    parser.add_argument("--rank-limit", type=int, default=20,
                        help="entries kept in the --rank-out file (default 20)")
    parser.add_argument("--statements-dir", default=None, metavar="DIR",
                        help="optional DIR/<id>.lean statement files used by "
                             "the tractability scorer")
    parser.add_argument("--exclude", action="append", default=[],
                        metavar="ID",
                        help="target id (or prefix, e.g. Hilbert5.) dropped "
                             "before ranking (repeatable)")
    args = parser.parse_args(argv)
    if args.limit < 0 or args.offset < 0:
        parser.error("--limit and --offset must be non-negative")
    if (args.dedup or args.focus_known or args.rank_out) and not args.lanes_out:
        parser.error("--dedup/--focus-known/--rank-out require --lanes-out")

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
        if args.dedup:
            index = load_dedup_index(args.dedup_cache)
            outcome = apply_dedup(lanes, index)
            lanes = outcome["lanes"]
            report_path = (Path(args.dedup_report) if args.dedup_report
                           else out_dir / "dedup-report.json")
            report_path.parent.mkdir(parents=True, exist_ok=True)
            report_path.write_text(
                json.dumps({"counts": outcome["counts"],
                            "dropped": outcome["dropped"]},
                           indent=2, ensure_ascii=False) + "\n",
                encoding="utf-8",
            )
            print(f"dedup: kept {outcome['counts']['kept']}, dropped "
                  f"{outcome['counts']['dropped']} -> {report_path}",
                  file=sys.stderr)
        if args.focus_known:
            lanes["known"] = prioritise_known(lanes["known"])
        for lane, entries in lanes.items():
            path = out_dir / f"{lane}.json"
            path.write_text(
                json.dumps(entries, indent=2, ensure_ascii=False) + "\n",
                encoding="utf-8",
            )
            print(f"{lane}: {len(entries)} target(s) -> {path}")
        if args.rank_out:
            pool = [entry for lane in LANES for entry in lanes[lane]]
            if args.exclude:
                def _excluded(entry):
                    pid = str(entry.get("id") or "")
                    return any(pid == ex or pid.startswith(ex)
                               for ex in args.exclude)
                before = len(pool)
                pool = [entry for entry in pool if not _excluded(entry)]
                print(f"excluded {before - len(pool)} target(s) before ranking",
                      file=sys.stderr)
            statements = {}
            if args.statements_dir:
                base = Path(args.statements_dir)
                for entry in pool:
                    path = base / f"{entry.get('id')}.lean"
                    if path.is_file():
                        statements[str(entry.get("id"))] = path.read_text(
                            encoding="utf-8", errors="replace")
            ranked = rank_tractable(pool, statements, limit=args.rank_limit)
            rank_path = Path(args.rank_out)
            rank_path.parent.mkdir(parents=True, exist_ok=True)
            rank_path.write_text(
                json.dumps(ranked, indent=2, ensure_ascii=False) + "\n",
                encoding="utf-8")
            verdicts = {}
            for entry in ranked:
                verdict = entry["tractability"]["verdict"]
                verdicts[verdict] = verdicts.get(verdict, 0) + 1
            print(f"ranked {len(ranked)} of {len(pool)}: {verdicts} -> {rank_path}",
                  file=sys.stderr)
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
