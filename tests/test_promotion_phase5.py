"""Phase 5 promotion-gate semantics and correction-guard regressions.

The gate's ``ALLOW`` is a citation-attribution result, not scientific
validation and not promotion authorization. These tests pin the added explicit
semantics and the narrow guard against unresolved refuted claims. They do not
change gate decisions or exit-code meanings.
"""

from __future__ import annotations

import importlib.util
import sys
from datetime import UTC, datetime
from pathlib import Path

import yaml

from frontier import promotion as PROMOTION

REPO = Path(__file__).resolve().parents[1]


def _load_gate():
    name = "frontier_promotion_gate_phase5_under_test"
    spec = importlib.util.spec_from_file_location(name, REPO / "tools" / "promotion_gate.py")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


GATE = _load_gate()
TODAY = datetime.now(UTC).date()
GENUINE = GATE.GENUINE_9052_SEC9


def _rfc_store() -> GATE.SourceStore:
    store = GATE.SourceStore(online=False, timeout=1.0)
    store._fixture = {
        9052: GATE.RfcDocument(
            number=9052,
            url="https://www.rfc-editor.org/rfc/rfc9052.txt",
            full_text=GATE._normalize_text(GENUINE),
            sections={"9": GATE._normalize_text(GENUINE)},
            origin="test",
        )
    }
    return store


def _artifact(doc: dict, artifact_id: str = "fnd-2026-9001") -> GATE.Artifact:
    return GATE.Artifact(
        path=REPO / "knowledge" / "findings" / f"{artifact_id}.yaml",
        rel=f"knowledge/findings/{artifact_id}.yaml",
        doc=doc,
    )


def _finding(**overrides) -> dict:
    doc = {
        "id": "fnd-2026-9001",
        "type": "finding",
        "status": "verified_conclusion",
        "epistemic_status": "verified_conclusion",
        "summary": "synthetic gate fixture",
        "classification": "implementation-spec-mismatch",
        "disclosure": "public",
        "provenance": {"created_by": {"kind": "model-agent", "model": "author-model"}},
        "links": {},
    }
    doc.update(overrides)
    return doc


def _evaluate(
    doc: dict,
    artifact_id: str = "fnd-2026-9001",
    objects: dict[str, dict] | None = None,
) -> GATE.ArtifactGateResult:
    art = _artifact(doc, artifact_id)
    by_id = {artifact_id: art}
    for linked_id, linked_doc in (objects or {}).items():
        by_id[linked_id] = GATE.Artifact(
            path=REPO / "knowledge" / "reviews" / f"{linked_id}.yaml",
            rel=f"knowledge/reviews/{linked_id}.yaml",
            doc=linked_doc,
        )
    result = GATE.evaluate_artifact(
        art,
        by_id,
        _rfc_store(),
        recheck_days=180,
        today=TODAY,
        online=False,
    )
    GATE.attach_ladder_results([result], {artifact_id: doc, **(objects or {})})
    return result


def _clean_check() -> dict:
    return {
        "id": "NC-1",
        "source": "https://www.rfc-editor.org/rfc/rfc9052.html#section-9",
        "section": "RFC 9052 section 9",
        "quoted": GENUINE,
        "checked_at": (TODAY.replace(day=1)).isoformat(),
        "checker": {"kind": "human", "identity": "independent-spec-analyst"},
        "verdict": "confirmed",
    }


def _supporting_review() -> dict:
    return {
        "id": "rev-2026-9001",
        "type": "review",
        "status": "complete",
        "independent": True,
        "role": "adversarial-critic",
        "verdict": "supports",
    }


def _candidate(**overrides) -> tuple[dict, dict[str, dict]]:
    finding = {
        "id": "fnd-2026-9001",
        "type": "finding",
        "status": "verified_conclusion",
        "epistemic_status": "verified_conclusion",
        "summary": "synthetic promotion candidate",
        "links": {
            "experiments": ["exp-2026-9001"],
            "observations": ["obs-2026-9001"],
            "reproducers": ["rpr-2026-9001"],
            "reviews": ["rev-2026-9001"],
            "verifications": ["vrf-2026-9001"],
        },
    }
    finding.update(overrides)
    objects = {
        "rev-2026-9001": _supporting_review(),
        "vrf-2026-9001": {"id": "vrf-2026-9001", "method": "executable", "status": "pass"},
        "rpr-2026-9001": {"id": "rpr-2026-9001", "status": "reproduced"},
    }
    return finding, objects


# --- gate semantics -------------------------------------------------------


def test_zero_normative_claims_is_vacuous_allow_with_explicit_semantics():
    result = _evaluate(_finding())
    payload = result.to_dict()
    assert result.decision == GATE.ALLOW
    assert result.claims_seen == 0 and result.live_claims == 0
    assert result.validation_stage == GATE.STAGE_NO_LIVE_CLAIMS
    assert payload["scope"] == GATE.GATE_SCOPE
    assert payload["promotion_authorization"]["authorized"] is False
    assert payload["ladder_eligibility"]["stage"] == PROMOTION.NOT_ELIGIBLE


def test_check_records_without_live_claims_are_record_check_only():
    doc = _finding(
        normative_checks=[_clean_check()],
        links={"reviews": ["rev-2026-9001"]},
    )
    result = _evaluate(doc, objects={"rev-2026-9001": _supporting_review()})
    assert result.decision == GATE.ALLOW
    assert result.live_claims == 0 and result.records_seen == 1
    assert result.validation_stage == GATE.STAGE_RECORD_CHECK_ONLY


def test_live_claim_with_valid_record_is_validation_pass_not_authorization():
    doc = _finding(
        normative_basis={"rfc_9052_section_9": GENUINE},
        normative_checks=[_clean_check()],
        links={"reviews": ["rev-2026-9001"]},
    )
    result = _evaluate(doc, objects={"rev-2026-9001": _supporting_review()})
    assert result.decision == GATE.ALLOW, [r.detail for r in result.reasons]
    assert result.validation_stage == GATE.STAGE_VALIDATION_PASS
    assert result.to_dict()["promotion_authorization"]["authorized"] is False


def test_missing_review_blocks_gate_and_is_labelled_blocked():
    doc = _finding(normative_basis={"rfc_9052_section_9": GENUINE})
    result = _evaluate(doc)
    assert result.decision == GATE.REFUSE
    assert result.validation_stage == GATE.STAGE_BLOCKED
    assert any(r.rule == GATE.G5_NO_REVIEW for r in result.blocking)


def test_results_json_carries_scope_semantics_and_ladder_summary():
    result = _evaluate(_finding())
    payload = GATE.results_json(
        [result], online=False, recheck_days=180, today=TODAY, blocking=[]
    )
    assert payload["scope"] == GATE.GATE_SCOPE
    assert payload["semantics"]["scientific_validation"] is False
    assert payload["promotion_authorization"]["authorized"] is False
    assert payload["ladder_eligibility"]["authoritative"] is False
    assert payload["ladder_eligibility"]["eligible_for_promotion"] == 0
    assert payload["artifacts"][0]["validation_stage"] == GATE.STAGE_NO_LIVE_CLAIMS


def test_unknown_finding_argument_is_a_tool_error_not_vacuous_allow():
    result = _evaluate(_finding())
    assert GATE.unresolved_finding_args(["fnd-2026-9001"], [result]) == []
    assert GATE.unresolved_finding_args(["fnd-2026-9999"], [result]) == ["fnd-2026-9999"]


# --- promotion helper stages ---------------------------------------------


def test_valid_candidate_is_eligible_and_returns_ladder_stage():
    finding, objects = _candidate()
    readiness = PROMOTION.ladder_readiness(finding, objects)
    assert readiness["stage"] == PROMOTION.ELIGIBLE_FOR_PROMOTION
    assert readiness["eligible"] is True
    assert PROMOTION.can_promote_finding(finding, objects) is True


def test_missing_evidence_is_not_eligible_not_blocked():
    finding, objects = _candidate()
    finding["links"].pop("reproducers")
    readiness = PROMOTION.ladder_readiness(finding, objects)
    assert readiness["stage"] == PROMOTION.NOT_ELIGIBLE
    assert "reproducer" in readiness["missing_evidence"]
    assert readiness["claim_blockers"] == []


def test_missing_or_unresolved_review_is_review_required():
    finding, objects = _candidate()
    objects["rev-2026-9001"]["verdict"] = "disputes"
    readiness = PROMOTION.ladder_readiness(finding, objects)
    assert readiness["stage"] == PROMOTION.REVIEW_REQUIRED
    assert readiness["review"]["status"] == PROMOTION.REVIEW_REQUIRED
    assert PROMOTION.can_promote_finding(finding, objects) is False


def test_unresolved_refuted_claim_blocks_eligibility():
    finding, objects = _candidate(
        correction_2026_11_25={
            "reason": "The HPKE half of this finding was invalid as RFC 9180 evidence.",
            "corrected_by": ["obs-2026-9002"],
            "status_unchanged": True,
        }
    )
    objects["obs-2026-9002"] = {
        "id": "obs-2026-9002",
        "supersedes": {"corrects": ["fnd-2026-9001"]},
    }
    readiness = PROMOTION.ladder_readiness(finding, objects)
    assert readiness["stage"] == PROMOTION.BLOCKED
    assert any("unresolved-refuted-claim" in b for b in readiness["claim_blockers"])
    assert PROMOTION.can_promote_finding(finding, objects) is False


def test_team_c_claims_refuted_shape_blocks_until_explicitly_resolved():
    finding, objects = _candidate(
        correction_2026_11_25={
            "reason": "The HPKE half was invalid as RFC 9180 evidence.",
            "corrected_by": ["obs-2026-9002"],
            "claims_refuted": [
                {
                    "id": "HPKE-5",
                    "state": "refuted",
                    "text": "HPKE Base mode wrapping matches CIRCL byte-for-byte.",
                }
            ],
            "resolution": {"status": "open", "resolved_by": []},
        }
    )
    objects["obs-2026-9002"] = {
        "id": "obs-2026-9002",
        "supersedes": {"corrects": ["fnd-2026-9001"]},
    }
    blockers = PROMOTION.claim_blockers(finding, objects)
    assert any("unresolved-refuted-claim" in b for b in blockers)
    assert PROMOTION.can_promote_finding(finding, objects) is False

    finding["correction_2026_11_25"]["resolution"] = {
        "status": "resolved",
        "resolved_by": ["rev-2026-9002", "vrf-2026-9002"],
    }
    assert PROMOTION.claim_blockers(finding, objects) == []
    assert PROMOTION.can_promote_finding(finding, objects) is True


def test_claims_withdrawn_spelling_is_also_recognised():
    finding, objects = _candidate(
        correction_2026_11_25={
            "reason": "The general canonical-form claim was withdrawn.",
            "claims_withdrawn": [{"id": "CBOR-1", "state": "withdrawn"}],
        }
    )
    assert any(
        "unresolved-refuted-claim" in b
        for b in PROMOTION.claim_blockers(finding, objects)
    )
    assert PROMOTION.can_promote_finding(finding, objects) is False


def test_explicit_refuted_subclaim_blocks_even_without_links():
    finding, objects = _candidate(
        correction_2026_10_03={
            "reason": "A sub-claim is refuted.",
            "refuted_subclaim": "The length is statically enforced by typing.",
        }
    )
    assert any(
        "unresolved-refuted-claim" in b
        for b in PROMOTION.claim_blockers(finding, objects)
    )
    assert PROMOTION.can_promote_finding(finding, objects) is False


def test_withdrawn_claim_state_blocks_unless_explicitly_resolved():
    finding, objects = _candidate(claim_states={"hpke": "withdrawn"})
    blockers = PROMOTION.claim_blockers(finding, objects)
    assert any("unresolved-withdrawn-claim" in b for b in blockers)
    finding["claim_states"] = {"hpke": {"state": "withdrawn", "resolved": True}}
    assert PROMOTION.claim_blockers(finding, objects) == []
    assert PROMOTION.can_promote_finding(finding, objects) is True


def test_missing_required_corrections_block():
    finding, objects = _candidate(
        correction_2026_11_25={
            "reason": "Scope needs re-stating.",
            "required_corrections": ["strike the refuted sentence"],
        }
    )
    blockers = PROMOTION.claim_blockers(finding, objects)
    assert any("unresolved-required-correction" in b for b in blockers)
    assert PROMOTION.can_promote_finding(finding, objects) is False


def test_stale_correction_links_are_reported_and_block():
    finding, objects = _candidate(
        correction_2026_11_25={
            "reason": "The HPKE half was invalid as RFC 9180 evidence.",
            "corrected_by": ["obs-2026-9999"],
        }
    )
    blockers = PROMOTION.claim_blockers(finding, objects)
    assert any("stale-correction-links" in b for b in blockers)
    assert PROMOTION.can_promote_finding(finding, objects) is False


def test_resolved_correction_does_not_block():
    finding, objects = _candidate(
        correction_2026_11_25={
            "reason": "The HPKE half was invalid as RFC 9180 evidence.",
            "corrected_by": ["obs-2026-9002"],
            "resolved": True,
        }
    )
    objects["obs-2026-9002"] = {
        "id": "obs-2026-9002",
        "supersedes": {"corrects": ["fnd-2026-9001"]},
    }
    assert PROMOTION.claim_blockers(finding, objects) == []
    assert PROMOTION.can_promote_finding(finding, objects) is True


def test_already_promoted_clean_finding_stays_eligible():
    finding, objects = _candidate(status="verified_conclusion")
    assert PROMOTION.can_promote_finding(finding, objects) is True


def test_already_promoted_but_refuted_finding_is_not_eligible():
    finding, objects = _candidate(
        status="verified_conclusion",
        correction_2026_11_25={
            "reason": "The HPKE half was invalid as RFC 9180 evidence.",
            "status_unchanged": True,
        },
    )
    assert PROMOTION.can_promote_finding(finding, objects) is False


def test_malformed_and_incomplete_state_fails_closed_without_raising():
    finding, objects = _candidate()
    assert PROMOTION.can_promote_finding(None, objects) is False
    assert PROMOTION.can_promote_finding(finding, None) is False
    finding["links"] = "not-a-mapping"
    assert PROMOTION.can_promote_finding(finding, objects) is False
    finding["links"] = {"reviews": [None, "rev-2026-9001"]}
    finding.pop("correction_2026_11_25", None)
    assert PROMOTION.ladder_readiness(finding, objects)["stage"] == PROMOTION.NOT_ELIGIBLE


def test_correction_without_invalidation_cue_does_not_block():
    finding, objects = _candidate(
        correction_2026_11_25={
            "reason": "Measured the matrix again across four implementations.",
            "corrected_by": ["obs-2026-9002"],
            "status_unchanged": True,
        }
    )
    objects["obs-2026-9002"] = {"id": "obs-2026-9002"}
    assert PROMOTION.claim_blockers(finding, objects) == []
    assert PROMOTION.can_promote_finding(finding, objects) is True


# --- real artifact regressions -------------------------------------------


def _corpus() -> dict[str, dict]:
    objects: dict[str, dict] = {}
    for path in (REPO / "knowledge").rglob("*.yaml"):
        try:
            doc = yaml.safe_load(path.read_text(encoding="utf-8"))
        except (OSError, yaml.YAMLError):
            continue
        if isinstance(doc, dict) and isinstance(doc.get("id"), str):
            objects[doc["id"]] = doc
    return objects


def test_fnd_2026_0008_refuted_claim_no_longer_authorizes_promotion():
    objects = _corpus()
    finding = objects["fnd-2026-0008"]
    readiness = PROMOTION.ladder_readiness(finding, objects)
    assert finding["status"] == "verified_conclusion"  # no status transition
    assert readiness["stage"] == PROMOTION.BLOCKED
    assert any("unresolved-refuted-claim" in b for b in readiness["claim_blockers"])
    assert PROMOTION.can_promote_finding(finding, objects) is False

    clean, clean_objects = _candidate()
    assert PROMOTION.can_promote_finding(clean, clean_objects) is True


def test_unrelated_verified_findings_are_not_falsely_rejected():
    objects = _corpus()
    # fnd-2026-0011 is an unrelated verified_conclusion finding; its clean
    # evidence chain must still qualify after the status and claim guards.
    assert PROMOTION.can_promote_finding(objects["fnd-2026-0011"], objects) is True
    assert PROMOTION.can_promote_finding(objects["fnd-2026-0010"], objects) is False
    assert "ineligible-status:disputed" in PROMOTION.claim_blockers(
        objects["fnd-2026-0010"], objects
    )

    finding, linked = _candidate(status="verified")
    assert PROMOTION.can_promote_finding(finding, linked) is True


def test_disputed_finding_with_green_links_is_not_eligible():
    finding, linked = _candidate(status="disputed")
    readiness = PROMOTION.ladder_readiness(finding, linked)
    assert readiness["stage"] == PROMOTION.BLOCKED
    assert "ineligible-status:disputed" in readiness["claim_blockers"]
    assert readiness["missing_evidence"] == []
    assert readiness["review"]["status"] == PROMOTION.REVIEW_READY
    assert PROMOTION.can_promote_finding(finding, linked) is False


def test_all_non_assertive_statuses_are_blocked():
    for status in (
        "disputed",
        "rejected",
        "stale",
        "superseded",
        "archived",
        "proposed",
        "under-review",
        "candidate",
        "escalate/security-sensitive",
    ):
        finding, linked = _candidate(status=status)
        blockers = PROMOTION.claim_blockers(finding, linked)
        assert any(b.startswith("ineligible-status:") for b in blockers), status
        assert PROMOTION.can_promote_finding(finding, linked) is False, status


def test_fnd_2026_0001_refuted_subclaim_is_also_blocked():
    objects = _corpus()
    finding = objects["fnd-2026-0001"]
    assert PROMOTION.can_promote_finding(finding, objects) is False
    assert any(
        "unresolved-refuted-claim" in b
        for b in PROMOTION.claim_blockers(finding, objects)
    )
