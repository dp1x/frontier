# Schemas

Machine-readable contracts for Frontier artifacts. `src/frontier/schema_validation.py`
loads the JSON Schema files here and is called by `frontier validate`. Graph-level
rules (dangling links, promotion evidence, index agreement) stay in
`src/frontier/validate.py`, because a single-document schema cannot check them.

Common envelope for every object:

| Field | Type | Notes |
|-------|------|-------|
| `id` | string | `<prefix>-<year>-<seq4>`, prefix must match type |
| `type` | enum | one of the 15 core types |
| `status` | enum | type-specific vocabulary (see schemas) |
| `created_at` / `updated_at` | ISO-8601 UTC | |
| `summary` | string | one line |
| `epistemic_status` | enum | idea, assumption, hypothesis, observation, interpretation, verified_conclusion — must not overstate |
| `provenance` | object | `created_by{kind, role, model, tool}`, `sources[]`, `parent`, `generation` |
| `links` | map | typed arrays of artifact IDs; must resolve repo-wide |
| `supersedes` | map | optional typed relations to artifacts this one corrects; see below |

### `supersedes`

The envelope's one optional field. `supersedes` states that THIS artifact
corrects, withdraws, or replaces a NAMED artifact — the direction is always
from the correcting artifact to the corrected one. Relations are typed, and
the type is the relation:

```yaml
supersedes:
  corrects: [obs-2026-0043]   # target's wording/scope was wrong; substance may survive
  withdraws: [fnd-2026-0014]  # target's claim is dead and nothing of it carries
  replaces: [msn-2026-0017]   # this artifact takes over the target's entire question
```

All three keys are optional, but an artifact with a non-empty `supersedes`
needs at least one, and every listed ID must resolve like any other link
(dangling supersession references fail validation). Nothing requires the
field: it is absent on all artifacts written before it existed, and adding it
is opt-in per artifact.

The four words are NOT interchangeable:

- `corrects` — the target made an error (wrong scope, wrong locator, wrong
  count) but part of it stands. Use it when the target's `status` stays as it
  is.
- `withdraws` — the target asserted something now known to be false. Use it
  when the target's `status` becomes `withdrawn`, `rejected`, or `superseded`.
- `replaces` — this artifact takes over the target's subject wholesale. Use
  it when the target becomes `superseded` and this artifact is its successor.

`supersedes` does not change the target's `status`: withdrawal is recorded in
`status`, and `supersedes` records *who did it and in what capacity*, which is
the information the corpus previously kept only in prose.

Statuses by type (highlights):

- **target**: `active` (all 7 observed targets); `title` and `selection_rationale` are required.
- **specification**: `current` or `disputed`; no field beyond the envelope is universal.
- **proof**: `verified` or `disputed`; kernel acceptance itself is decided by Lean, not JSON Schema.
- **report**: `final`, `complete`, `current` or `superseded`; retrospectives are not evidence for a claim.
- **mission**: pending, active, verified, disproved, inconclusive-after-budget,
  blocked-by-missing-evidence, superseded, abandoned-with-reason,
  escalate/security-sensitive. Terminal ⇒ `terminal_reason` required.
- **finding**: proposed, under-review, verified, rejected, disputed, stale,
  superseded, archived, escalate/security-sensitive. `verified` requires
  experiment+observation+reproducer+independent review+deterministic
  verification linked.
- **verification**: method ∈ executable | formal-verifier | differential |
  deterministic-script | reproduction — never agent-assertion.
- **review**: `independent` bool + role; synthesizer reviews cannot satisfy
  independent-review requirements for promotion.
- **experiment**: carries `compute_decision{location, isolation}` and
  reproducible command(s).
- **observation**: carries `environment{where, isolation, ...}` and raw captured
  results.
- **implementation**: `pinned` or `current`; identity is required in one of
  four observed forms below.

## Implementation contract

`implementation.schema.json` is deliberately non-permissive. Every document
needs the full envelope plus exactly one identity profile, selected with
`oneOf`:

| Profile | Observed artifacts | Required implementation fields |
|---------|-------------------|--------------------------------|
| cohort record | imp-2026-0018..0024 | `title`, `name`, `repo`, `language`, `version`, `adapter{path, version_in_adapter}` |
| upstream survey | imp-2026-0001..0006 | `title`, `upstream`, `language`, pinned `version{pinned, ref}`, `build_profile`, and `analysis` or `admission_rationale` |
| library record | imp-2026-0007..0017, 0025..0027 | `title`, `library.name`, plus version evidence (`version_pinning`, `implementation_lineage`, or `library.version`) |
| repository change | imp-2026-0028 | `implementation{component, changes}`, `environment{where, isolation, versions}`, non-empty `evidence_paths` |

`links` and `supersedes` accept only typed arrays of valid artifact IDs;
`provenance.created_by.kind` is a closed enum; timestamps must be ISO-8601
UTC. Unknown top-level keys are rejected: a genuinely new field is a schema
change, not an implicit permission. `imp-2026-0028` passes this schema in
strict mode without an exception.

## Phase 5 contracts: target, specification, proof, report

These four schemas were derived from the 45 real artifacts of those types, not
from an imagined ideal vocabulary. They enforce the common envelope, an
ID-to-type match and closed status/epistemic/creator-kind enums in every case.

| Schema | Required beyond envelope | Core shapes enforced | Deliberate limit |
|--------|--------------------------|----------------------|------------------|
| `target.schema.json` | `title`, `selection_rationale` (7/7) | `candidates[]` keyed by `implementation`, `excluded[]{candidate, reason}`, `candidate_implementations[]{id,name,repo,lineage}`, `candidate_test_vectors[]{source,url,independence}`; candidate specifications accept the observed prose-or-record form | Unknown top-level keys refused; all 20 observed keys enumerated |
| `specification.schema.json` | none: only the envelope is shared by all 10 | `document_identity{fetched_at,...}`, `normative_propositions[]{id,topic}`, `audit_axes[]{axis,rule_ref,description}`, `specifications[]{id,url,title,status}` | New non-null narrative keys allowed; normative prose cannot be Schema-checked |
| `proof.schema.json` | `title`, `theorem_statements`, `kernel_check`, `spec_citations`, `scope_disclosure`, `reproducer`, `follow_up`, `disclosure`, `limitations` (3/3) | 11-field `kernel_check` with non-negative counters; `theorem_statements` keys `T<n>_...` with prose or string arrays; non-empty citation/follow-up lists | Lean kernel acceptance is outside JSON Schema; this schema checks recorded bookkeeping only |
| `report.schema.json` | none: no type-specific field is shared by all 25 | `sections`, `commits_this_session{note,list}`, `validation_at_close`, `remaining_uncertainties` (prose or keyed lists), `independent_reproduction`, negative-result lists | Per-session narrative keys are open but must be non-null; reports are retrospectives, not evidence |

Shared rules for these four schemas:

- `links` is a non-empty object whose values are typed artifact-ID arrays; an
  empty ID array is allowed (observed in several targets/specifications/reports).
- `supersedes` accepts the three documented relations and valid IDs. An empty
  mapping `{}` is also accepted: 3 historical artifacts (spc-2026-0007,
  spc-2026-0008, rpt-2026-0023) use it as an explicit no-op, and the graph
  validator already treats it as no relations. Unknown relations and malformed
  IDs still fail.
- `provenance.created_by.kind` is `human`, `model-agent` or
  `deterministic-tool`; `sources` is a non-empty string array.
  `provenance.generation` is an integer in three schemas; the report schema
  also accepts `null` (rpt-2026-0023..0025 record no generation), without a
  compatibility exception. `spc-2026-0004` records `provenance.remeasured_by`
  as a typed optional block.

## Authoritative type -> schema inventory

`SCHEMA_BY_TYPE` in `src/frontier/schema_validation.py` is the authority; this
table mirrors it and is checked by `tests/test_schema_validation.py`. A
`None` entry is a real gap, not a permissive pass.

| Artifact type | ID prefix | Schema | State |
|---------------|-----------|--------|-------|
| target | `tgt` | `target.schema.json` | enforced |
| specification | `spc` | `specification.schema.json` | enforced |
| implementation | `imp` | `implementation.schema.json` | enforced |
| hypothesis | `hyp` | `hypothesis.schema.json` | enforced |
| experiment | `exp` | `experiment.schema.json` | enforced |
| observation | `obs` | `observation.schema.json` | enforced |
| reproducer | `rpr` | `reproducer.schema.json` | enforced |
| review | `rev` | `review.schema.json` | enforced |
| verification | `vrf` | `verification.schema.json` | enforced |
| finding | `fnd` | `finding.schema.json` | enforced |
| conjecture | `cnj` | — | gap: no artifacts; no speculative schema |
| proof | `prf` | `proof.schema.json` | enforced for envelope/bookkeeping; Lean kernel decides theorem acceptance |
| report | `rpt` | `report.schema.json` | enforced for envelope/named blocks; narrative sections open |
| mission | `msn` | `mission.schema.json` | enforced |
| ai-io prompt | `aio` | — | not an evidence artifact; Markdown request document |

`knowledge/indices`, `knowledge/notes`, `knowledge/process-findings` and
`missions/embargoed/README.md` are not artifacts and are not schema-checked.

## Compatibility policy

`localdocs/schema-compat.yaml` (version 2) records **artifact IDs, a reason,
and the exact schema-error fingerprints** covered for each legacy document.
Default `frontier validate` suppresses only the listed errors for the listed
artifact. `--strict-schemas` and `tools/validate_schemas.py --strict` ignore the
file entirely and fail on every schema error.

A fingerprint is `<json path>: <validator>@<first 8 hex digits of
SHA-256(error.message)>`, for example
`$.constraints[2]: type@5d41402a`. The digest binds the exact message: a
different missing field or changed enum value at the same JSON path is a
different error and cannot reuse the exception. The file stays auditable
because the path and validator are plain text; the message itself is available
in strict-mode output.

Both directions fail closed:

- Every listed fingerprint must still occur in the artifact. A stale
  fingerprint is an error, including when the artifact now conforms entirely.
- Every current schema error in a listed artifact must be listed. A new or
  mutated error is reported with its exact artifact path and JSON location,
  even when the entry's prose reason describes different drift.
- Unknown artifact IDs, malformed or duplicate fingerprints, unknown exception
  fields, an empty `errors` list, and empty reasons are configuration errors.

No schema was weakened to accommodate a listed artifact.

At the Phase 4 baseline the allowlist contains 142 artifact IDs covering 409
raw schema errors; all 28 implementation artifacts, including
`imp-2026-0028`, conform without exception. Phase 5 added four schemas over
45 previously unchecked artifacts (353 checked in total) without adding or
removing any exception: version 2 enumerates the same **142 artifacts / 409
suppressed errors** as 409 exact fingerprints, and strict mode still reports
**409 errors**, all from the nine Phase 4 types. Legal historical shapes that
would otherwise have needed a
waiver were modelled directly: empty `supersedes` mappings, null report
generation, and the two shapes of `document_identity.pdf` / `derived_text`.

```powershell
frontier validate --repo .                       # compatibility mode
frontier validate --repo . --strict-schemas      # every schema error fails
python tools/validate_schemas.py --repo .        # standalone, compatibility mode
python tools/validate_schemas.py --repo . --strict
```
