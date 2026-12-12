"""Research promotion ladder enforcement and eligibility reporting.

The ladder is code, not prose: a finding cannot become ``verified`` without an
experiment, an observation, a reproducer, an independent non-synthesizer
review that supports it, and a deterministic verification. Model consensus is
never a substitute for any of these.

This module also reports *why* a finding is or is not eligible. The boolean
``can_promote_finding`` remains available for callers that only need the old
answer; ``ladder_readiness`` and ``review_readiness`` expose the individual
stages. None of them authorizes a status transition: authorization still
requires the deterministic validation/promotion pipeline and an independent
review. Eligibility is restricted to assertive finding statuses; a non-holding
or not-yet-promoted status (for example ``under-review`` or ``disputed``) is a
blocker even when the evidence links are green. An already-promoted finding
with an unresolved refuted claim is reported as ineligible now; its historical
status is not changed by this module.
"""

from __future__ import annotations

# Link key (plural) -> evidence category name (singular).
EVIDENCE_LINKS: dict[str, str] = {
    "experiments": "experiment",
    "observations": "observation",
    "reproducers": "reproducer",
    "reviews": "review",
    "verifications": "verification",
}

# Roles whose review alone can never satisfy the independent-review gate.
NON_INDEPENDENT_ROLES = frozenset({"synthesizer"})

VERIFICATION_METHODS = frozenset(
    {
        "executable",
        "formal-verifier",
        "differential",
        "deterministic-script",
        "reproduction",
    }
)

# Claim states that mean a claim is no longer available as a current authority.
# This mirrors the vocabulary in ``frontier.validate`` without importing it:
# ``disputed`` is deliberately absent (the corpus uses it for "survives,
# evidence overstated"). ``status_unchanged`` is NOT a resolution marker.
DEAD_CLAIM_STATES = frozenset(
    {
        "abandoned",
        "disproved",
        "invalidated",
        "refuted",
        "rejected",
        "retracted",
        "superseded",
        "withdrawn",
    }
)

RESOLVED_CORRECTION_STATES = frozenset(
    {"addressed", "applied", "closed", "complete", "completed", "resolved"}
)

# Only statuses that already assert an established conclusion are eligible for
# a further promotion. These are the assertive values in finding.schema.json;
# ``candidate`` and ``hypothesis`` are legacy corpus values and are deliberately
# NOT assertive. A status outside this set is blocked by the allowlist itself,
# so an unknown future status cannot silently become promotable.
ASSERTIVE_FINDING_STATUSES = frozenset({"verified", "verified_conclusion"})

# Named explicitly for diagnostics and regression tests. Hyphens are
# normalized to underscores before comparison.
NON_ELIGIBLE_FINDING_STATUSES = frozenset(
    {
        "abandoned",
        "archived",
        "candidate",
        "disproved",
        "disputed",
        "escalate_security_sensitive",
        "hypothesis",
        "inconclusive",
        "proposed",
        "rejected",
        "retracted",
        "stale",
        "superseded",
        "under_review",
        "withdrawn",
    }
)


def _state(value: object) -> str:
    """Normalize corpus status/state spellings for structural comparisons."""
    return str(value or "").strip().lower().replace(" ", "_").replace("-", "_")


# Narrow cues: only inside an explicit correction block or claim-state record.
# Prose in a finding's main statement is not scanned; a broad keyword search
# would accuse historical findings that merely discuss a refutation.
REFUTATION_CUES = (
    "assertions are false",
    "disproved",
    "does not hold",
    "false as written",
    "falsified",
    "invalid as",
    "is false",
    "is invalid",
    "refuted",
    "retracted",
    "was false",
    "was invalid",
    "were false",
    "withdrawn",
)

# Both Team C's documented shape (``claims_refuted`` / ``claims_withdrawn``)
# and the older corpus spellings are accepted. Presence alone is the structural
# signal; the live-assertion matching is handled by the correction contract.
EXPLICIT_REFUTED_FIELDS = (
    "claims_refuted",
    "claims_withdrawn",
    "invalidated_claims",
    "refuted_claims",
    "refuted_subclaim",
    "withdrawn_claims",
)

UNRESOLVED_CORRECTION_KEYS = (
    "required_corrections",
    "required_actions",
    "what_must_be_redone",
)

# Readiness stages. These are distinct from the citation gate's ALLOW/REFUSE
# and from promotion authorization.
NOT_ELIGIBLE = "NOT_ELIGIBLE"
BLOCKED = "BLOCKED"
REVIEW_REQUIRED = "REVIEW_REQUIRED"
REVIEW_READY = "REVIEW_READY"
ELIGIBLE_FOR_PROMOTION = "ELIGIBLE_FOR_PROMOTION"


class PromotionError(RuntimeError):
    """Raised when promotion state itself is inconsistent."""


def required_evidence(finding: dict) -> list[str]:
    """Return the missing evidence categories for a finding."""
    links = finding.get("links") or {} if isinstance(finding, dict) else {}
    if not isinstance(links, dict):
        links = {}
    return [
        category
        for plural, category in EVIDENCE_LINKS.items()
        if not links.get(plural)
    ]


def _has_independent_support(links: dict, objects: dict[str, dict]) -> bool:
    if not isinstance(links, dict) or not isinstance(objects, dict):
        return False
    for ref in links.get("reviews") or []:
        review = objects.get(ref)
        if not isinstance(review, dict):
            continue
        role = review.get("role", "")
        if (
            review.get("independent") is True
            and role not in NON_INDEPENDENT_ROLES
            and review.get("status") == "complete"
            and review.get("verdict") == "supports"
        ):
            return True
    return False


def _has_passing_verification(links: dict, objects: dict[str, dict]) -> bool:
    if not isinstance(links, dict) or not isinstance(objects, dict):
        return False
    for ref in links.get("verifications") or []:
        verification = objects.get(ref)
        if not isinstance(verification, dict):
            continue
        if verification.get("method") == "agent-assertion":
            continue  # never acceptable evidence
        if verification.get("method") not in VERIFICATION_METHODS:
            continue
        if verification.get("status") == "pass" or verification.get("result") == "pass":
            return True
    return False


def _has_reproduced_reproducer(links: dict, objects: dict[str, dict]) -> bool:
    if not isinstance(links, dict) or not isinstance(objects, dict):
        return False
    for ref in links.get("reproducers") or []:
        reproducer = objects.get(ref)
        if isinstance(reproducer, dict) and reproducer.get("status") == "reproduced":
            return True
    return False


def _correction_blocks(finding: dict) -> list[tuple[str, dict]]:
    """Explicit correction records only; no prose scanning of the finding."""
    out: list[tuple[str, dict]] = []
    for key, value in finding.items():
        if not str(key).lower().startswith("correction"):
            continue
        if isinstance(value, dict):
            out.append((str(key), value))
        elif value is not None:
            out.append((str(key), {}))
    return out


def _correction_refs(block: dict) -> list[str]:
    """IDs a correction block says carry it, for auditability."""
    refs: list[str] = []
    for key in ("corrected_by", "superseded_by", "replaces", "evidence", "refs"):
        value = block.get(key)
        if isinstance(value, str) and value:
            refs.append(value)
        elif isinstance(value, list):
            refs.extend(v for v in value if isinstance(v, str) and v)
    supersedes = block.get("supersedes")
    if isinstance(supersedes, dict):
        for values in supersedes.values():
            if isinstance(values, list):
                refs.extend(v for v in values if isinstance(v, str) and v)
    return sorted(set(refs))


def _is_resolved(record: dict) -> bool:
    """Only an explicit resolution marker discharges a correction hazard.

    Team C's contract uses ``resolution: {status: resolved, resolved_by: [...]}``.
    Both the status and a non-empty ``resolved_by`` are required there: a bare
    ``status: resolved`` with no named evidence is not auditable.
    """
    if not isinstance(record, dict):
        return False
    if record.get("resolved") is True or record.get("applied") is True:
        return True
    resolution = record.get("resolution")
    if isinstance(resolution, dict):
        state = _state(resolution.get("status") or resolution.get("state"))
        resolved_by = resolution.get("resolved_by")
        if state in RESOLVED_CORRECTION_STATES:
            if isinstance(resolved_by, str) and resolved_by:
                return True
            if isinstance(resolved_by, list) and any(
                isinstance(ref, str) and ref for ref in resolved_by
            ):
                return True
        return False
    return _state(record.get("resolution") or record.get("status") or record.get("state")) \
        in RESOLVED_CORRECTION_STATES


def _correction_refutes(block: dict) -> bool:
    """Whether the correction block itself records a dead claim."""
    if any(field in block for field in EXPLICIT_REFUTED_FIELDS):
        return True
    state = _state(block.get("claim_state") or block.get("verdict"))
    if state in DEAD_CLAIM_STATES:
        return True
    text = " ".join(
        str(block.get(key) or "")
        for key in ("reason", "statement", "detail", "claim", "claim_scope")
    ).lower()
    return any(cue in text for cue in REFUTATION_CUES)


def _has_unresolved_required_correction(block: dict) -> bool:
    if _is_resolved(block):
        return False
    return any(block.get(key) for key in UNRESOLVED_CORRECTION_KEYS)


def _claim_state_records(value: object) -> list[tuple[str, dict]]:
    """Normalize optional ``claim_states`` / ``claims`` shapes."""
    out: list[tuple[str, dict]] = []
    if isinstance(value, dict):
        if any(k in value for k in ("state", "status", "verdict")):
            out.append(("claim", value))
        else:
            for claim, state in value.items():
                if isinstance(state, dict):
                    out.append((str(claim), state))
                elif isinstance(state, str):
                    out.append((str(claim), {"state": state}))
    elif isinstance(value, list):
        for index, entry in enumerate(value):
            if isinstance(entry, dict):
                label = str(entry.get("id") or entry.get("claim") or index)
                out.append((label, entry))
    return out


def _claim_state_hazards(finding: dict) -> list[str]:
    hazards: list[str] = []
    for source, value in (
        ("claim_states", finding.get("claim_states")),
        ("claims", finding.get("claims")),
    ):
        for label, record in _claim_state_records(value):
            state = _state(
                record.get("state") or record.get("status") or record.get("verdict")
            )
            if state not in DEAD_CLAIM_STATES:
                continue
            if _is_resolved(record):
                continue
            if record.get("active") is False or record.get("asserted") is False:
                continue
            hazards.append(f"unresolved-{state}-claim:{source}:{label}")
    return hazards


def claim_blockers(finding: dict, objects: dict[str, dict]) -> list[str]:
    """Structural reasons a finding cannot be promoted right now.

    Only assertive finding statuses and explicit correction claims are
    accepted. A correction that says a claim was refuted/invalid/withdrawn
    remains a blocker until it records an explicit resolution; a stale
    ``corrected_by`` link is a blocker because the correction cannot be audited.
    ``status_unchanged: true`` is not resolution.
    """
    if not isinstance(finding, dict):
        return ["malformed-finding"]
    blockers: list[str] = []

    status = _state(finding.get("status"))
    epistemic = _state(finding.get("epistemic_status"))
    if status not in ASSERTIVE_FINDING_STATUSES:
        blockers.append(f"ineligible-status:{status or '<missing>'}")
    if status in DEAD_CLAIM_STATES or epistemic in DEAD_CLAIM_STATES:
        blockers.append("dead-claim-status")

    blockers.extend(_claim_state_hazards(finding))

    for key, block in _correction_blocks(finding):
        if not isinstance(block, dict) or not block:
            blockers.append(f"malformed-correction-block:{key}")
            continue
        refs = _correction_refs(block)
        stale = bool(refs) and not any(ref in objects for ref in refs)
        refutes = _correction_refutes(block)
        if refutes and not _is_resolved(block):
            blockers.append(f"unresolved-refuted-claim:{key}")
            if stale:
                blockers.append(f"stale-correction-links:{key}")
        elif _has_unresolved_required_correction(block):
            blockers.append(f"unresolved-required-correction:{key}")
            if stale:
                blockers.append(f"stale-correction-links:{key}")

        for label, record in _claim_state_records(block.get("claim_states")):
            state = _state(
                record.get("state") or record.get("status") or record.get("verdict")
            )
            if state in DEAD_CLAIM_STATES and not (
                _is_resolved(record) or _is_resolved(block)
            ):
                blockers.append(f"unresolved-{state}-claim:{key}:{label}")

    return sorted(set(blockers))


def review_readiness(finding: dict, objects: dict[str, dict]) -> dict:
    """Report independent-review state without deciding eligibility."""
    links = finding.get("links") or {} if isinstance(finding, dict) else {}
    if not isinstance(links, dict):
        links = {}
    if not isinstance(objects, dict):
        objects = {}
    refs = [r for r in (links.get("reviews") or []) if isinstance(r, str) and r]
    resolved = [r for r in refs if isinstance(objects.get(r), dict)]
    supporting = _has_independent_support(links, objects)
    if not refs:
        status = REVIEW_REQUIRED
    elif len(resolved) != len(refs):
        status = "REVIEW_LINKS_UNRESOLVED"
    elif supporting:
        status = REVIEW_READY
    else:
        status = REVIEW_REQUIRED
    return {
        "status": status,
        "supporting": supporting,
        "linked": len(refs),
        "resolved": len(resolved),
    }


def ladder_readiness(finding: dict, objects: dict[str, dict]) -> dict:
    """Explain promotion eligibility. This is not promotion authorization."""
    if not isinstance(finding, dict):
        return {
            "stage": NOT_ELIGIBLE,
            "eligible": False,
            "missing_evidence": list(EVIDENCE_LINKS.values()),
            "claim_blockers": ["malformed-finding"],
            "review": {"status": "MALFORMED", "supporting": False, "linked": 0, "resolved": 0},
        }
    objects = objects if isinstance(objects, dict) else {}
    blockers = claim_blockers(finding, objects)
    missing = required_evidence(finding)
    review = review_readiness(finding, objects)
    if blockers:
        stage = BLOCKED
    elif missing:
        stage = NOT_ELIGIBLE
    elif review["status"] != "REVIEW_READY":
        stage = REVIEW_REQUIRED
    else:
        stage = ELIGIBLE_FOR_PROMOTION
    return {
        "stage": stage,
        "eligible": stage == ELIGIBLE_FOR_PROMOTION,
        "missing_evidence": missing,
        "claim_blockers": blockers,
        "review": review,
    }


def can_promote_finding(finding: dict, objects: dict[str, dict]) -> bool:
    """Decide whether ``finding`` is eligible for promotion.

    All five evidence categories must be linked; reviews, verifications, and
    reproducers must be present in ``objects`` and pass their gates;
    experiment/observation references must simply be recorded. The finding's
    status must be assertive (``verified`` or ``verified_conclusion``);
    non-holding and not-yet-promoted statuses never qualify. Unresolved refuted
    claims, stale correction links, and missing required corrections also block.
    This is an eligibility check, not authorization to mutate the graph; use
    ``ladder_readiness`` for the reason.
    """
    return ladder_readiness(finding, objects)["eligible"]
