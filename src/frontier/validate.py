"""Structural validation of the Frontier evidence graph.

Research state is machine-checked: required fields, ID/type agreement, status
vocabularies, promotion evidence rules, cross-reference resolution, duplicate
detection, mission-directory/status consistency, and agreement between the
derived ``knowledge/indices`` files and the artifacts they summarise.
``validate_repo`` must pass on a clean checkout; CI fails on any structural
error.
"""

from __future__ import annotations

import re
import subprocess
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import yaml

from frontier.ids import ArtifactId, IdError
from frontier.schema_validation import validate_artifact_schemas

EPISTEMIC_STATUSES = frozenset(
    {
        "idea",
        "assumption",
        "hypothesis",
        "observation",
        "interpretation",
        "verified_conclusion",
    }
)

ENVELOPE_FIELDS = (
    "id",
    "type",
    "status",
    "created_at",
    "updated_at",
    "summary",
    "epistemic_status",
    "provenance",
    "links",
)

# Closed vocabulary of mission domains. Adding one is an explicit change here
# and in localdocs/schemas/mission.schema.json; tests/test_domain_allowlist.py
# fails when the two lists drift apart.
DOMAINS = frozenset(
    {
        "cryptography",
        "compilers",
        "formal",
        "interop",
        "networking",
        "operating-systems",
        "distributed-systems",
        "security",
        "protocols",
        "systems",
        "numeric-computing",
    }
)

MISSION_TERMINAL = frozenset(
    {
        "verified",
        "disproved",
        "inconclusive-after-budget",
        "superseded",
        "abandoned-with-reason",
    }
)

BUDGET_FIELDS = (
    "max_attempts",
    "max_independent_reviews",
    "max_compute_runs",
    "diminishing_returns_window",
    "max_auto_descendants",
)

COMPUTE_CLASSES = frozenset({"lightweight", "medium", "heavy"})

EVIDENCE_LINKS = ("experiments", "observations", "reproducers", "reviews", "verifications")

VERIFICATION_METHODS = frozenset(
    {
        "executable",
        "formal-verifier",
        "differential",
        "deterministic-script",
        "reproduction",
    }
)

DISCLOSURE_VALUES = frozenset({"public", "embargoed", "escalate/security-sensitive"})

# ``supersedes`` is the envelope's only OPTIONAL field, so it must be checked
# for shape wherever it appears without being required anywhere. The three
# relations are distinct on purpose: correcting a fact, withdrawing a claim
# and taking over a subject are different acts with different consequences for
# the target's status.
SUPERSESSION_RELATIONS = ("corrects", "withdraws", "replaces")

# Mission status -> allowed queue directories.
MISSION_DIRS = {
    "pending": {"pending"},
    "active": {"active"},
    "blocked-by-missing-evidence": {"active", "completed"},
}
_TERMINAL_MISSION_DIRS = {"completed", "archive", "embargoed"}

# Artifact type -> knowledge subdirectory names.
TYPE_DIRS = {
    "target": {"targets"},
    "specification": {"specifications"},
    "implementation": {"implementations"},
    "hypothesis": {"hypotheses"},
    "experiment": {"experiments"},
    "observation": {"observations"},
    "reproducer": {"reproducers"},
    "review": {"reviews"},
    "verification": {"verifications"},
    "finding": {"findings"},
    "conjecture": {"conjectures"},
    "proof": {"proofs"},
    "report": {"reports"},
}

_MISSION_QUEUE = ("pending", "active", "completed", "archive", "embargoed")
# Discovery aids (frontier.index output, human notes) are not evidence
# artifacts and carry no envelope; the validator must not police them.
_SKIP_KNOWLEDGE_DIRS = {"indices", "notes"}
_INDEX_SKIP_DIRS = {"indices", "notes"}

# Index files are derived from artifacts, never authoritative: they are exempt
# from envelope validation but must not contradict the artifacts they summarise.
INDEX_FILENAMES = ("by-status.yaml", "by-type.yaml")


@dataclass
class RepoValidationResult:
    ok: bool
    errors: list[str] = field(default_factory=list)
    warnings: list[str] = field(default_factory=list)


def _validate_mission(doc: dict, did: str) -> list[str]:
    errors: list[str] = []
    domain = doc.get("domain")
    # A non-string value is invalid, not a crash: frozenset membership raises
    # TypeError on an unhashable list, which a YAML artifact can carry.
    if not isinstance(domain, str) or domain not in DOMAINS:
        errors.append(f"{did}: unknown domain {domain!r}")
    budget = doc.get("budget")
    if not isinstance(budget, dict):
        errors.append(f"{did}: mission requires a budget object")
    else:
        for name in BUDGET_FIELDS:
            value = budget.get(name)
            if not isinstance(value, int) or isinstance(value, bool) or value < 0:
                errors.append(f"{did}: budget.{name} must be a non-negative integer")
    for list_field in ("acceptance_criteria", "stopping_conditions"):
        value = doc.get(list_field)
        if not isinstance(value, list) or not value:
            errors.append(f"{did}: mission requires non-empty {list_field}")
    compute = doc.get("compute")
    if not isinstance(compute, dict) or compute.get("expected_class") not in COMPUTE_CLASSES:
        errors.append(
            f"{did}: compute.expected_class must be one of {sorted(COMPUTE_CLASSES)}"
        )
    status = doc.get("status")
    if status in MISSION_TERMINAL and not doc.get("terminal_reason"):
        errors.append(
            f"{did}: terminal mission status {status!r} requires a terminal_reason"
        )
    return errors


def _validate_finding(doc: dict, did: str) -> list[str]:
    errors: list[str] = []
    links = doc.get("links") or {}
    if doc.get("status") in ("verified", "verified_conclusion"):
        missing = [key for key in EVIDENCE_LINKS if not links.get(key)]
        if missing:
            errors.append(
                f"{did}: verified finding requires the full evidence chain "
                f"(missing links: {', '.join(missing)}); verification cannot be "
                "claimed without experiment, observation, reproducer, independent "
                "review, and deterministic verification"
            )
    disclosure = doc.get("disclosure")
    if disclosure is not None and disclosure not in DISCLOSURE_VALUES:
        errors.append(f"{did}: invalid disclosure {disclosure!r}")
    return errors


def _validate_verification(doc: dict, did: str) -> list[str]:
    method = doc.get("method")
    if method is not None and method not in VERIFICATION_METHODS:
        return [
            f"{did}: verification method {method!r} is not deterministic; "
            "agent-assertion can never serve as verification method"
        ]
    return []


def validate_document(doc: object) -> list[str]:
    """Validate a single artifact document. Empty list means valid."""
    if not isinstance(doc, dict):
        return ["document is not a mapping"]
    errors: list[str] = []
    did = doc.get("id")
    dtype = doc.get("type")
    label = str(did) if did else "<no-id>"

    for name in ENVELOPE_FIELDS:
        if name not in doc or doc[name] is None or doc[name] == "":
            errors.append(f"{label}: missing required envelope field {name!r}")

    if isinstance(did, str) and isinstance(dtype, str):
        try:
            aid = ArtifactId.parse(did)
            if not aid.matches_type(dtype):
                errors.append(
                    f"{did}: id prefix does not match declared type {dtype!r}"
                )
        except IdError as exc:
            errors.append(f"{label}: bad id ({exc})")

    epistemic = doc.get("epistemic_status")
    if epistemic is not None and epistemic not in EPISTEMIC_STATUSES:
        errors.append(f"{label}: invalid epistemic_status {epistemic!r}")

    provenance = doc.get("provenance")
    if provenance is not None and not isinstance(provenance, dict):
        errors.append(f"{label}: provenance must be a mapping")
    links = doc.get("links")
    if links is not None and not isinstance(links, dict):
        errors.append(f"{label}: links must be a mapping")
    errors.extend(_validate_supersedes_shape(doc, label))

    if dtype == "mission":
        errors.extend(_validate_mission(doc, label))
    elif dtype == "finding":
        errors.extend(_validate_finding(doc, label))
    elif dtype == "verification":
        errors.extend(_validate_verification(doc, label))
    return errors


def _validate_supersedes_shape(doc: dict, label: str) -> list[str]:
    """Check the OPTIONAL ``supersedes`` field's shape.

    Absent is valid and is the case for every artifact written before the
    field existed, so only a present value is policed: unknown relation keys,
    non-list values, and empty relations are refused. Whether the named IDs
    resolve is a graph question and belongs to ``_check_references``.
    """
    if "supersedes" not in doc:
        return []
    block = doc["supersedes"]
    if not isinstance(block, dict):
        return [f"{label}: supersedes must be a mapping of relation -> artifact ids"]
    errors: list[str] = []
    for relation in sorted(block):
        if relation not in SUPERSESSION_RELATIONS:
            errors.append(
                f"{label}: unknown supersedes relation {relation!r}; "
                f"use one of {', '.join(SUPERSESSION_RELATIONS)}"
            )
            continue
        value = block[relation]
        if not isinstance(value, list):
            errors.append(
                f"{label}: supersedes.{relation} must be a list of artifact ids"
            )
        elif not value:
            errors.append(
                f"{label}: supersedes.{relation} is empty; omit the relation "
                "instead of listing no targets"
            )
    return errors


def _iter_yaml_docs(root: Path):
    """Yield ``(relative_path, doc_or_error_dict)`` for repo YAML objects."""
    folders = [root / "missions" / name for name in _MISSION_QUEUE]
    knowledge_root = root / "knowledge"
    if knowledge_root.is_dir():
        folders.extend(
            child
            for child in sorted(knowledge_root.iterdir())
            if child.is_dir() and child.name not in _SKIP_KNOWLEDGE_DIRS
        )
    for folder in folders:
        if not folder.is_dir():
            continue
        for path in sorted(folder.rglob("*.yaml")):
            rel = path.relative_to(root)
            try:
                doc = yaml.safe_load(path.read_text(encoding="utf-8"))
            except Exception as exc:  # report malformed YAML, don't crash
                yield rel, {"__error__": str(exc)}
                continue
            if isinstance(doc, dict):
                yield rel, doc


def validate_repo(root: Path, *, strict_schemas: bool = False) -> RepoValidationResult:
    """Validate the whole repository research state.

    ``strict_schemas=True`` ignores the legacy compatibility allowlist and
    reports every JSON Schema failure.
    """
    root = Path(root)
    errors: list[str] = []
    warnings: list[str] = []

    entries = list(_iter_yaml_docs(root))
    docs: list[tuple[Path, dict]] = []
    seen_ids: dict[str, str] = {}
    defined_ids: set[str] = set()

    for rel, doc in entries:
        if "__error__" in doc:
            errors.append(f"{rel}: unparseable YAML: {doc['__error__']}")
            continue
        docs.append((rel, doc))
        did = doc.get("id")
        if isinstance(did, str) and did:
            if did in seen_ids:
                errors.append(
                    f"duplicate id {did} at {rel} (first seen at {seen_ids[did]})"
                )
            else:
                seen_ids[did] = str(rel)
            defined_ids.add(did)

    for rel, doc in docs:
        label = str(doc.get("id")) if doc.get("id") else str(rel)
        for message in validate_document(doc):
            errors.append(f"{rel}: {message}")
        _check_location(rel, doc, label, errors)
        _check_references(rel, doc, label, defined_ids, errors, root)

    errors.extend(check_index_consistency(root, docs))
    errors.extend(check_evidence_committed_claims(root, docs))
    errors.extend(check_epistemic_status_consistency(docs))
    errors.extend(check_superseded_authority(docs))
    errors.extend(validate_artifact_schemas(root, strict=strict_schemas).errors)

    return RepoValidationResult(ok=not errors, errors=errors, warnings=warnings)


# Statuses that mean the artifact's own claim does NOT currently hold. An
# artifact in one of these states cannot also be a verified conclusion: the
# pair is self-refuting, whatever the prose says.
NON_HOLDING_STATUSES = frozenset(
    {"disputed", "rejected", "withdrawn", "superseded", "abandoned"}
)


def check_epistemic_status_consistency(
    docs: list[tuple[Path, dict]]
) -> list[str]:
    """Refuse ``verified_conclusion`` on an artifact that does not hold.

    Seven artifacts asserted both that a conclusion was verified and that it
    was disputed, rejected or withdrawn -- fnd-2026-0001, -0004, -0005, -0006,
    -0013, -0014 and prf-2026-0003. A reader resolving the pair by
    ``epistemic_status`` would treat a withdrawn claim as settled.

    This is deliberately a mechanical pair check, not a judgement about prose.
    What a *disputed* artifact's residual verified content is worth is an
    epistemic question this repository has not settled; whether the two fields
    may disagree at all is not.
    """
    errors: list[str] = []
    for _rel, doc in docs:
        if not isinstance(doc, dict):
            continue
        status = doc.get("status")
        epistemic = doc.get("epistemic_status")
        if status in NON_HOLDING_STATUSES and epistemic == "verified_conclusion":
            errors.append(
                f"{doc.get('id', '<unknown>')}: epistemic_status "
                f"'verified_conclusion' contradicts status '{status}'. An "
                "artifact whose claim is disputed, rejected or withdrawn "
                "cannot also record that the conclusion was verified; state "
                "what survives in the prose instead."
            )
    return errors


# Statuses that mean the artifact's own claim is DEAD -- the thing it
# asserted is known not to hold.  ``disputed`` is deliberately absent: this
# repository uses it for "the claim survives, the evidence was overstated"
# (see the summaries of fnd-2026-0001, fnd-2026-0005 and fnd-2026-0010), so a
# disputed artifact is still citable.  A rejected, withdrawn or superseded
# one is not an authority for anything.
DEAD_CLAIM_STATUSES = frozenset(
    {
        "rejected",
        "withdrawn",
        "superseded",
        "abandoned",
        "archived",
        "invalidated",
        "retracted",
        "refuted",
        "disproved",
    }
)

# Statuses that assert a conclusion has been established.
HOLDING_STATUSES = frozenset(
    {"verified", "verified_conclusion", "proved", "final", "pass"}
)

# Reference slots that mean "this artifact is BUILT ON that one", as opposed to
# links that merely record what was examined.  A review listing the finding it
# reviewed, or a report listing every finding in the corpus, is not resting on
# any of them -- obs-2026-0058 states that distinction outright and treats
# treating link-carriers as contaminated as overstating the blast radius.  These
# three slots are the ones the corpus uses to declare a dependency, a parentage
# or an authority.
AUTHORITY_REFERENCE_KEYS = ("dependencies", "provenance.parent", "links.specifications")


def _authority_references(doc: dict) -> list[tuple[str, str]]:
    """Every ``(slot, id)`` this artifact declares itself built on."""
    out: list[tuple[str, str]] = []
    for dep in doc.get("dependencies") or []:
        if isinstance(dep, str) and dep:
            out.append(("dependencies", dep))
    parent = (doc.get("provenance") or {}).get("parent")
    if isinstance(parent, str) and parent:
        out.append(("provenance.parent", parent))
    specs = (doc.get("links") or {}).get("specifications")
    if isinstance(specs, list):
        out.extend(("links.specifications", s) for s in specs if isinstance(s, str) and s)
    return out


def check_superseded_authority(docs: list[tuple[Path, dict]]) -> list[str]:
    """Refuse a current conclusion that rests on a dead claim.

    ``msn-2026-0017`` stood ``verified`` while resting on ``fnd-2026-0013``
    (``rejected``) and ``spc-2026-0004`` (``disputed``, normative extract
    withdrawn).  Nothing caught it because the dependency was expressed as a
    plain ID and the retraction lived in the target's prose.  Recording the
    relation as ``supersedes`` and then VALIDATING it makes the contradiction a
    graph fact instead of a thing a reader has to notice.

    The check is narrow on purpose, because a rule that fires on everything is
    useless.  Three filters do the work:

    * **Only dead claims.**  ``disputed`` is excluded: the corpus uses it for
      "survives, evidence overstated", which is citable.  See
      ``DEAD_CLAIM_STATUSES``.
    * **Only authority edges.**  ``links.findings`` and friends record what was
      examined; ``dependencies``, ``provenance.parent`` and
      ``links.specifications`` declare what the artifact is built on.  Counting
      examination links would fire on 91 edges in this corpus instead of 4.
    * **Acknowledgement discharges it.**  An artifact that itself records the
      supersession -- by naming the dead authority in ``supersedes``, or by
      saying so in its own text -- has already confronted it and is carrying
      the correction forward.  That is exactly what a corrected artifact is
      supposed to look like, so it must not be an error.
    """
    by_id: dict[str, dict] = {}
    for _rel, doc in docs:
        if isinstance(doc, dict) and isinstance(doc.get("id"), str):
            by_id[doc["id"]] = doc

    errors: list[str] = []
    for rel, doc in docs:
        if not isinstance(doc, dict):
            continue
        status = doc.get("status")
        epistemic = doc.get("epistemic_status")
        if status not in HOLDING_STATUSES and epistemic != "verified_conclusion":
            continue
        acknowledged = _declared_supersessions(doc)
        for slot, ref in _authority_references(doc):
            target = by_id.get(ref)
            if target is None or target.get("status") not in DEAD_CLAIM_STATUSES:
                continue
            if ref in acknowledged or _textually_acknowledges(doc, ref):
                continue
            errors.append(
                f"{rel}: {doc.get('id', '<unknown>')} asserts a current "
                f"conclusion (status={status!r}, "
                f"epistemic_status={epistemic!r}) while resting on {ref} via "
                f"{slot}, whose status is {target.get('status')!r}. A dead "
                "claim is not an authority. Record the relation in "
                "'supersedes' (corrects/withdraws/replaces) or state the "
                "correction in this artifact, or re-open the conclusion."
            )
    return errors


def _declared_supersessions(doc: dict) -> set[str]:
    """IDs this artifact names in its ``supersedes`` block, in any relation."""
    block = doc.get("supersedes")
    if not isinstance(block, dict):
        return set()
    out: set[str] = set()
    for values in block.values():
        if isinstance(values, list):
            out.update(v for v in values if isinstance(v, str))
    return out


def _textually_acknowledges(doc: dict, ref: str) -> bool:
    """True when the artifact's own prose confronts ``ref``'s dead status.

    Most of the corpus predates the field and records corrections in prose --
    ``corrected_by:``, ``superseded_by:``, ``what_is_withdrawn:``.  Requiring
    the field everywhere would make every historical correction an error,
    which is the opposite of what the record is for.  The window is one
    paragraph around the ID rather than the whole document, because the corpus
    convention is to name the superseded artifact beside the correction.
    """
    cues = (
        "supersed",
        "withdraw",
        "retract",
        "refut",
        "correct",
        "replac",
        "no longer",
        "not evidence",
        "must not",
        "is false",
        "was wrong",
        "disput",
        "reject",
    )
    lowered_ref = ref.lower()
    for text in _iter_text(doc):
        lowered = text.lower()
        idx = lowered.find(lowered_ref)
        if idx == -1:
            continue
        window = lowered[max(0, idx - 400) : idx + 400]
        if any(cue in window for cue in cues):
            return True
    return False


def check_evidence_committed_claims(
    root: Path, docs: list[tuple[Path, dict]]
) -> list[str]:
    """Refuse an artifact that calls gitignored evidence "committed".

    Six formal artifacts justified their conclusions by "the committed .olean
    proof terms under formal/.lake/build".  ``.gitignore`` line 78 excludes
    ``formal/.lake/`` and ``git ls-files formal/.lake`` returns nothing, so the
    files are local-only and exist in no clone.  AGENTS.md carves out an
    exception for build products that *are* evidence -- and that exception was
    being reasoned from an existence that is false.

    The check is about a claim about the repository's own tracked state, so it
    resolves the path through ``git ls-files`` rather than guessing.  It fires
    only when an artifact asserts BOTH that something is committed AND names a
    path that is not tracked; prose that merely mentions the files is left
    alone.
    """
    root = Path(root)
    errors: list[str] = []
    tracked = _tracked_paths(root)
    if tracked is None:
        # Not a git checkout, or git is unavailable: cannot resolve the claim,
        # so decline rather than guess. Never blocks.
        return errors

    for rel, doc in docs:
        if not isinstance(doc, dict):
            continue
        for text in _iter_text(doc):
            if "commit" not in text.lower():
                continue
            # The claim is specifically that EVIDENCE is committed, and the
            # two must appear in the same SENTENCE. Across a sentence boundary
            # they are unrelated prose: obs-2026-0017 says "the prior session
            # committed claims T1=..." in one sentence and "re-grep the .olean
            # output" in another, and neither sentence makes the claim. The
            # window is one sentence, not one adjacent pair -- "The committed
            # term <path> is the evidence" puts a path between the two words.
            for sentence in re.split(r"(?<=[.;!?])\s+|\n", text):
                low = sentence.lower()
                if "commit" not in low:
                    continue
                if not re.search(r"\.olean|evidence|proof term", low):
                    continue
                if _corrects_the_claim(sentence):
                    continue
                for raw in _olean_paths(sentence):
                    candidate = raw.lstrip("./")
                    if candidate in tracked:
                        continue
                    errors.append(
                        f"{rel}: asserts evidence is committed but {raw!r} is "
                        "not tracked by git. Gitignored build output is local-only; "
                        "either track it or stop calling it committed. "
                        "See obs-2026-0056."
                    )
    return errors


def _olean_paths(sentence: str) -> list[str]:
    """Every ``*.olean`` PATH named in ``sentence``.

    A bare ``.olean`` with no directory component names no specific artifact, so
    it is not a claim about one.  The regex has to be greedy over the path
    prefix: ``[\\w./-]*\\.olean`` on "the .olean proof terms" yields only
    ``".olean"``, because a space separates the token from the preceding word.
    That is correct behaviour and is why a bare mention is skipped, but it also
    means a path like ``formal/.lake/build/lib/Formal/LengthCheck.olean`` is
    captured whole.  Backslash paths are normalised by the caller.
    """
    out: list[str] = []
    for match in re.finditer(r"[A-Za-z0-9_.\-/\\]*\.olean", sentence):
        token = match.group(0).replace("\\", "/")
        if "/" in token:
            out.append(token)
    # A trailing mention is still a mention: "the committed term
    # formal/.lake/build/X.olean is the evidence" ends the match at the
    # sentence boundary, which a lookahead-free regex handles but a bounded
    # window does not.
    if not out:
        for match in re.finditer(r"[A-Za-z0-9_.\-/\\]*\.olean\W*$", sentence):
            token = match.group(0).replace("\\", "/").rstrip(".,;:!? ")
            if "/" in token:
                out.append(token)
    return out


def _corrects_the_claim(text: str) -> bool:
    """True when the sentence negates or corrects the claim rather than making it.

    The corpus convention is to preserve a refuted claim verbatim and then
    correct it in the same field.  A record that says the evidence is *not*
    committed, or that says the phrase was wrong, must not be caught by a check
    about making the claim -- otherwise recording a correction would itself
    become a validation error.
    """
    lowered = text.lower()
    if not re.search(r"\bcommitted\b", lowered):
        return False
    # The claim is specifically that EVIDENCE is committed. Ordinary prose --
    # "the prior session committed claims T1=...", "re-derivable from the
    # committed source" -- is not that claim and is excluded by the caller's
    # sentence-level window, not here. This function answers only one question:
    # does a correction cue retire the claim?
    cues = (
        "not committed", "no longer committed", "never committed",
        "is false", "was false", "were false", "refuted", "incorrect",
        "was wrong", "were wrong", "not tracked", "gitignored",
        "do not call", "stop calling", "does not exist", "local-only",
    )
    return any(cue in lowered for cue in cues)


def _tracked_paths(root: Path) -> set[str] | None:
    """Paths git currently tracks, normalized to forward slashes."""
    try:
        proc = subprocess.run(
            ["git", "-C", str(root), "ls-files", "-z"],
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
    except (OSError, subprocess.SubprocessError):
        return None
    if proc.returncode != 0:
        return None
    return {p for p in proc.stdout.split("\0") if p}


def _iter_text(node: Any):
    """Yield every string leaf in a loaded YAML document."""
    if isinstance(node, str):
        yield node
    elif isinstance(node, dict):
        for value in node.values():
            yield from _iter_text(value)
    elif isinstance(node, list):
        for item in node:
            yield from _iter_text(item)


def load_index(root: Path) -> dict[str, dict]:
    """Read the derived index files into ``{filename: mapping}``."""
    root = Path(root)
    index_dir = root / "knowledge" / "indices"
    loaded: dict[str, dict] = {}
    for name in INDEX_FILENAMES:
        path = index_dir / name
        if not path.is_file():
            continue
        try:
            data = yaml.safe_load(path.read_text(encoding="utf-8"))
        except Exception as exc:
            loaded[name] = {"__error__": str(exc)}
            continue
        loaded[name] = data if isinstance(data, dict) else {"__error__": "not a mapping"}
    return loaded


def check_index_consistency(root: Path, docs: list[tuple[Path, dict]]) -> list[str]:
    """Check that ``knowledge/indices/*`` agrees with the artifacts on disk.

    Index files are derived views (``frontier.index.rebuild_index``), so the
    artifacts are the truth: an index entry that asserts a different status or
    type than its artifact is a defect, and an artifact the index omits is a
    defect in the opposite direction. Files under ``knowledge/indices`` are not
    themselves validated as artifacts (no envelope, no IDs allocated); this
    check only compares them against the artifacts they summarise.
    """
    root = Path(root)
    index_dir = root / "knowledge" / "indices"
    if not index_dir.is_dir():
        return []

    errors: list[str] = []
    # A mis-pathed rebuild once wrote knowledge/indices/knowledge/indices/*.yaml,
    # and because files under knowledge/indices are not validated as artifacts,
    # two tracked 4-byte "{}" stubs sat in the repository undetected. Refuse any
    # nested index tree outright: a derived view has exactly one location.
    for nested in sorted(index_dir.rglob("*")):
        if nested.is_dir() and (nested / "by-status.yaml").is_file():
            errors.append(
                f"knowledge/indices/{nested.relative_to(index_dir).as_posix()}: "
                "nested index directory; knowledge/indices is a derived view with "
                "exactly one location. Delete it and rebuild from the repository root."
            )
    truth = {
        doc["id"]: doc
        for _rel, doc in docs
        if isinstance(doc.get("id"), str) and doc.get("id")
    }
    indexes = load_index(root)

    status_index = indexes.get("by-status.yaml")
    if status_index is not None:
        errors.extend(
            f"knowledge/indices/by-status.yaml: {msg}"
            for msg in _compare_index(
                status_index, truth, key=lambda doc: str(doc.get("status")), label="status"
            )
        )
    type_index = indexes.get("by-type.yaml")
    if type_index is not None:
        errors.extend(
            f"knowledge/indices/by-type.yaml: {msg}"
            for msg in _compare_index(
                type_index, truth, key=lambda doc: str(doc.get("type")), label="type"
            )
        )
    return errors


def _compare_index(
    index: dict, truth: dict[str, dict], *, key, label: str
) -> list[str]:
    if "__error__" in index:
        return [f"unparseable index file ({index['__error__']})"]

    messages: list[str] = []
    seen: dict[str, str] = {}
    for bucket, ids in index.items():
        if not isinstance(ids, list):
            messages.append(f"{bucket!r} must hold a list of ids, found {type(ids).__name__}")
            continue
        for did in ids:
            if not isinstance(did, str):
                messages.append(f"non-string id {did!r} under {bucket!r}")
                continue
            doc = truth.get(did)
            if doc is None:
                messages.append(
                    f"{did} is indexed under {label} {bucket!r} but no such artifact exists"
                )
                continue
            actual = key(doc)
            if actual != bucket:
                messages.append(
                    f"{did} is indexed under {label} {bucket!r} but its artifact says {actual!r}"
                )
            seen[did] = actual

    missing = sorted(set(truth) - set(seen))
    if missing:
        preview = ", ".join(missing[:5])
        suffix = "" if len(missing) <= 5 else f", ... (+{len(missing) - 5} more)"
        messages.append(
            f"{len(missing)} artifact(s) absent from the index: {preview}{suffix}; "
            "regenerate with frontier.index.rebuild_index"
        )
    return messages


def _parts_after_root(rel: Path) -> tuple[str, ...]:
    return rel.parts


def _check_location(rel: Path, doc: dict, label: str, errors: list[str]) -> None:
    parts = _parts_after_root(rel)
    if len(parts) < 3:
        return
    dtype = doc.get("type")
    if dtype == "mission":
        current_dir = parts[1]
        status = doc.get("status")
        allowed = MISSION_DIRS.get(status, _TERMINAL_MISSION_DIRS)
        if current_dir not in allowed or parts[0] != "missions":
            errors.append(
                f"{label}: mission with status {status!r} stored at {rel} - "
                f"directory location must match status (allowed: missions/"
                f"{'|missions/'.join(sorted(allowed))})"
            )
        return
    expected_dirs = TYPE_DIRS.get(dtype)
    if not expected_dirs:
        return
    if parts[0] == "knowledge":
        subdir = parts[1]
        if subdir not in expected_dirs:
            errors.append(f"{label}: {dtype} stored under knowledge/{subdir}/")


def _check_references(
    rel: Path,
    doc: dict,
    label: str,
    defined_ids: set[str],
    errors: list[str],
    repo_root: Path,
) -> None:
    refs: list[str] = []
    for key in ("candidate_targets", "dependencies"):
        values = doc.get(key) or []
        refs.extend(v for v in values if isinstance(v, str))
    links = doc.get("links") or {}
    if isinstance(links, dict):
        for values in links.values():
            if isinstance(values, list):
                refs.extend(v for v in values if isinstance(v, str))
    supersedes = doc.get("supersedes") or {}
    if isinstance(supersedes, dict):
        for values in supersedes.values():
            if isinstance(values, list):
                refs.extend(v for v in values if isinstance(v, str))
    # Mission `artifacts` may mix ID references and repository-relative file
    # paths.  Each entry is resolved against ``defined_ids`` first; if that
    # fails we fall back to checking the file exists on disk (allowing paths
    # like ``openssl_fips_report/openssl_fips_report.tsv``).
    artifacts = doc.get("artifacts") or []
    if isinstance(artifacts, list):
        for v in artifacts:
            if not isinstance(v, str):
                continue
            if v in defined_ids:
                refs.append(v)
                continue
            # Treat as a relative file path under the repo root.
            candidate = repo_root / v
            if not candidate.exists():
                refs.append(v)  # report as dangling
    for ref in refs:
        if ref not in defined_ids:
            errors.append(
                f"{label}: dangling reference to missing artifact {ref}"
            )
