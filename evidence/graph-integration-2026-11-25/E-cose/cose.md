# COSE — RFC 9052 duplicate-label behaviour with raw CBOR

**Operation:** `frontier-exec-2026-11-25`  **Mission:** COSE — duplicate labels
**Worktree:** `C:\Users\Dhane\frontier-execution\2026-11-25\wt\cose` (branch `exec/2026-11-25-cose`, HEAD `f961b7d`, changes uncommitted)
**Date of execution:** 2026-11-25
**Status: CONFIRMED** — RFC 9052 **§3** duplicate-label nonconformance (single header map MUST be unique; a message whose label appears multiple times MUST be rejected as malformed) reproduced in pycose 1.1.0 by execution, supported by §9's "MUST NOT parse and process". `go-cose` v1.3.0 is conformant on the same corpus. No claim is made about any implementation not run.

**Revision 2026-11-25 (after independent review):** the review (`reviews/cose-review.md`, verdict
REVISE) reproduced the headline result and raised one substantive normative objection plus four
documentation defects. Changes: the `a0`/`b''` sub-claim is **withdrawn as a §3 deviation** and
recorded as unresolved, probably resolved in pycose's favour (§8.5, §11.4, §14); the
parse-and-process limitation is corrected — an application-level check **is** possible via
`msg.phdr_encoded` (§11.5); the verdict now leads with §3's unambiguous MUST-reject and keeps §9 as
support (status line, §8.4); the 7-of-13 `verify_signature() is True` count is stated separately
from the 10-of-13 processed count (§8.4); D5/B2 are marked compound and M7's control is identified
(§8.2, §11.7); and the cbor2 5.6.5/6.1.4 confounder is neutralised by a container-type probe rather
than by version choice (§7, §11.1). The empirical matrix, the corpus and the core conclusion are
unchanged.

> The acceptance that matters here is **pycose 1.1.0 verifying a COSE_Sign1 whose single protected
> map repeats the label `1`**. RFC 9052 §3 says such a message MUST be rejected as malformed, and
> §9 says an application MUST NOT parse and process it. pycose parses all ten duplicate-bearing
> fixtures that reach it and returns `True` from `verify_signature()` for seven of them (§8.4); the
> claim is established from the library's own return values, not inferred. The three duplicate
> fixtures pycose rejects are rejected for their *values*, not for the duplicate, and a twin-control
> measurement (§5.5) prevents those cells from being counted as conformance.

---

## 1. Task

Test RFC 9052 duplicate-label behaviour with raw CBOR:

1. Read `cose-cross-impl/` and the relevant RFC 9052 §9 claim; verify the exact normative text.
2. Build `COSE_Sign1` fixtures with duplicate label `1`, conflicting `alg`, `1` vs `"alg"` (tstr), duplicate `kid`, a cross-bucket duplicate, and unique-label controls, plus relevant malformed encodings.
3. Sign the raw protected bstr with a fixed Ed25519 key where possible; verify each fixture with an independent raw-CBOR parser before testing libraries.
4. Test pycose, and go-cose if feasible. Record decode path, verify path, effective header, accept/reject, error.
5. Distinguish lossy decoding from verifier signature binding; do not call an acceptance a violation without the exact §9 text.

## 2. Exact files inspected

Repository (worktree `wt\cose`):

- `AGENTS.md`, `pyproject.toml`
- `cose-cross-impl/oracle/cose_oracle.py`
- `cose-cross-impl/runner/run_matrix.py`
- `cose-cross-impl/adapters/lib_pycose_adapter.py`, `adapters/lib_go_cose_adapter.py`
- `cose-cross-impl/vectors/gen_vectors.py` (header-ordering / message-construction axes)
- `knowledge/specifications/spc-2026-0004.yaml` (records that the duplicate-key rule lives in RFC 9052 §9, not RFC 8949)
- `tools/fixtures/rfc_sections.yaml` (recorded RFC text: §3, §4.4, §9 for RFC 9052)
- `tests/test_x509_minimal_corpus.py` (test conventions: `importorskip`, path injection)
- `C:\Users\Dhane\frontier-execution\2026-11-25\reviews\cose-review.md` (independent review; the
  revision in §8.5, §8.4, §11 and §14 responds to it)

pycose 1.1.0 source (`C:\Users\Dhane\frontier\.venv\Lib\site-packages\pycose`):

- `messages/cosemessage.py` (`decode`, `_base_structure`), `messages/cosebase.py` (`from_cose_obj`, `__init__`, `_parse_header`, `phdr_encoded`), `messages/sign1message.py` (`_create_sig_structure`), `messages/signcommon.py` (`verify_signature`, `get_attr` path)
- `headers.py`, `utils.py` (`_CoseAttribute.from_id`), `algorithms.py` (`EdDSA`, `Algorithm.value_parser = CoseAlgorithm.from_id`), `keys/cosekey.py` (`CoseKey.verify`), `keys/okp.py` (`OKPKey.__init__`)

go-cose v1.3.0 source (`C:\Users\Dhane\go\pkg\mod\github.com\veraison\go-cose@v1.3.0`):

- `cbor.go` (`decMode` options, `deterministicBinaryString`), `headers.go` (`Headers`, `MarshalProtected`, `UnmarshalFromRaw`, `ensureVerificationAlgorithm`, `headerLabelValidator`), `sign1.go` (`UnmarshalCBOR`, `Verify`, `toBeSigned`, `doUnmarshal`), `ed25519.go`, `verifier.go`, `errors.go`

External: RFC 9052 (see §3).

## 3. Specification / source references

**Primary source fetched:** `https://www.rfc-editor.org/rfc/rfc9052.txt`, fetched 2026-11-25,
**149 835 bytes, SHA-256 `01eecd7f646537600e7aad665b1fa581ce6ec33dae4ef4add0997aaf38cd0a45`**.
Local copy kept at `evidence/cose/rfc9052.txt`.

**Local recorded fixture:** `tools/fixtures/rfc_sections.yaml` records RFC 9052 at
`recorded_at: 2026-10-04T16:16:56+00:00`, `body_bytes: 149835`, `body_sha256: 01eecd7f…0a45` — the
same identity as the fetch. `cose-cross-impl/duplicate-labels/check_rfc_text.py` confirms the
fixture's §9 text is a **verbatim substring** of the fetched document after whitespace
normalisation and de-hyphenation. Every quotation used below passed that check.

**RFC 9052 §3, "Header Parameters" (verbatim) — the primary rule for this finding:**

> Labels in each of the maps MUST be unique.  When processing messages,
> if a label appears multiple times, the message MUST be rejected as
> malformed.  Applications SHOULD verify that the same label does not
> occur in both the protected and unprotected header parameters.  If
> the message is not rejected as malformed, attributes MUST be obtained
> from the protected bucket, and only if an attribute is not found in
> the protected bucket can that attribute be obtained from the
> unprotected bucket.

This sentence is unconditional for messages: no scope bullet narrows it, it covers both buckets,
and it is the rule the verdict rests on. Two consequences used later: the **single-map rule is a
MUST-reject** for messages, and the **cross-bucket rule is a SHOULD**. The same §3 paragraph also
contains the sentence that decides the empty-map question (§8.5):

> The zero-length byte string encoding is preferred, because it is both
> shorter and the version used in the serialization structures for
> cryptographic computation.

**RFC 9052 §9, "CBOR Encoding Restrictions", third bullet (verbatim) — supporting:**

> Applications MUST NOT generate messages with the same label used
> twice as a key in a single map.  Applications MUST NOT parse and
> process messages with the same label used twice as a key in a
> single map.  Applications can enforce the parse-and-process
> requirement by using parsers that will fail the parse step or by
> using parsers that will pass all keys to the application, and the
> application can perform the check for duplicate keys.

This is the clause the mission names. It names two *sufficient* enforcement mechanisms — **(a)** the
parser fails, or **(b)** the parser passes *all* keys to the application and the application
checks (the "can enforce … by" phrasing is not an exhaustive list). A decoder that silently keeps
one of two entries does neither. §9's scope bullet ("The restriction applies to the encoding of the
`Sig_structure`, the `Enc_structure`, and the `MAC_structure`") is why §9 is cited as support and
not as the primary rule; see §11.6.

**RFC 9052 §1.5 (verbatim):** `label = int / tstr`, and

> In a CBOR map defined by this specification, the presence a label
> that is neither a text string nor an integer is an error.  Applications
> can either fail processing or process messages by ignoring incorrect
> labels; however, they MUST NOT create messages with incorrect labels.

**RFC 9052 §4.4 (verbatim):** the `Sig_structure` field 2 is

> The protected attributes from the body structure, encoded in a bstr type.
> If there are no protected attributes, a zero-length byte string is used.

**RFC 9052 §3 (verbatim, empty protected map):**

> Recipients MUST accept both a zero-length byte string and a zero-
> length map encoded in a byte string.

and on re-encoding:

> this will result in a failure to verify unless the re-encoded byte string is identical to the decoded byte string.

The four sentences quoted in this paragraph and the previous one pull against each other on the
empty-map case, and §8.5 treats the result as unresolved rather than as a violation by either
implementation. The duplicate-label verdict does not depend on them: the only empty protected maps
in the corpus are C5 and B3, and neither carries a duplicate.

## 4. Hypothesis

- **H1 (duplicate label, single map):** a decoder that materialises a map into a host-language
  dictionary cannot see a repeated label; if the verifier then computes `Sig_structure` from the
  *received* protected bytes, the signature over the duplicated map verifies and the message is
  "parsed and processed" — the behaviour RFC 9052 §3's MUST-reject (and §9's MUST-NOT, as support)
  forbids.
- **H2 (conflicting `alg`):** the effective algorithm is whichever duplicate the decoder keeps
  (last-wins for the Python stack), so the accepted algorithm is decided by map order, not by the
  registered label.
- **H3 (`1` vs `"alg"`):** these are *different labels* under `label = int / tstr`; §9's duplicate
  sentence does not apply. A decoder that aliases the tstr onto the registered parameter creates a
  conflict the spec does not name.
- **H4 (lossy decode vs signature binding):** header lossiness and signature binding are separable.
  A library can collapse the header map and still bind the signature to the raw bytes (safe for
  signature validation, ambiguous for policy); it can also normalise the protected map in
  `Sig_structure`, which changes what the signature covers. Which of the two normalisations is
  correct for the *empty* map is a separate, unresolved question (§8.5) and is not part of the
  duplicate-label hypothesis.
- **H5 (cross-bucket):** §3's cross-bucket rule is a SHOULD; a library that ignores it is not in
  violation, and a library that enforces it is not "stricter than the RFC".

**Competing hypothesis (the one that would falsify the verdict):** the library rejects the message
at parse because of the duplicate. Measured directly, per fixture, per library.

## 5. Method

1. **Fixture construction from raw CBOR.** `cose-cross-impl/duplicate-labels/raw_cbor.py` provides a
   duplicate-preserving encoder (maps built from an ordered list of already-encoded key/value pairs)
   and a strict decoder (definite lengths only; non-minimal arguments and trailing bytes rejected;
   maps decode to an ordered **pair list**, not a dict). Python `dict` cannot express the input, so
   nothing in the pipeline builds the protected map from a dict.
2. **Fixed signing key.** Ed25519 with the RFC 8032 §7.1 TEST 1 seed
   `9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60`. The generator **derives** the
   public key and asserts it equals the constant, so the key is checked, not transcribed.
   `Sig_structure = ["Signature1", bstr(protected_bytes), bstr(h""), bstr(payload)]`, encoded with
   definite lengths and minimal arguments (RFC 9052 §9).
3. **Fixture verification gate before any library.** `verify_fixtures.py` re-parses each message's
   bytes with the strict parser and checks: tag 18; 4-element array of (bstr, map, bstr, bstr); the
   protected/unprotected entries **exactly** as declared, in wire order with duplicates; the
   `Sig_structure` rebuilt from parsed bytes; the Ed25519 signature under `cryptography` 50.0.1; and,
   for the rebinding group, that the signature does **not** verify over the transmitted bytes.
   Where maps have no duplicates, the parser's reading is also cross-checked against cbor2.
   A fixture that fails aborts the matrix.
4. **Two adapters, one vocabulary.** `adapters/pycose_adapter.py` (in-process) and
   `adapters/go_cose_adapter.py` (subprocess to a Go driver). Each reports decode result/error, the
   header maps the library ends up with, the algorithm it resolves, the `Sig_structure` it actually
   feeds to Ed25519, and the verify result. The runner compares that `Sig_structure` against two
   independent constructions: over the **transmitted** protected bytes and over the bytes the
   signature was actually made over.
5. **Attribution by twin control.** For each duplicate fixture whose *value* is also invalid
   (M4/M5/M6) a twin with the same invalid value and **no duplicate** is run. If the twin also fails
   to decode, the rejection is not evidence about duplicate detection and is recorded
   `REJECTED_NOT_ATTRIBUTABLE`. go-cose additionally emits an explicit duplicate-key error, recorded
   as `duplicate_hint`.
6. **Environment isolation, and neutralising the confounder.** pycose 1.1.0 cannot decode *any*
   message under the canonical venv's cbor2 6.1.4, because `cbor2.loads` returns tuples and
   frozendicts while pycose tests `isinstance(..., list)` and `type(phdr) is not dict` (§7, §11.1).
   The matrix cells were measured in an isolated venv with cbor2 5.6.5. The version difference was
   then **neutralised rather than assumed away**: `evidence/cose/probe_cbor2_confounder.py` wraps
   `cbor2.loads` under 6.1.4 to convert only `tuple`→`list` and `frozendict`→`dict` (after the C
   decoder has already collapsed the map, so duplicate semantics are untouched) and re-runs the
   pycose cells. The duplicate acceptance reproduces exactly (§7), so it is not an artefact of
   cbor2 5.6.5's semantics. Measured separately: cbor2 6.1.4 exposes `allow_duplicate_keys=False`
   (`CBORDecodeError: error decoding map: Duplicate map key: 1`), a conformant path pycose does not
   use; cbor2 5.6.5 rejects that keyword argument outright.

## 6. Actual commands executed

All Python runs used `PYTHONDONTWRITEBYTECODE=1`. `$PY_COSE` =
`C:\Users\Dhane\frontier-execution\2026-11-25\envs\cose\Scripts\python.exe`; `$PY_CANON` =
`C:\Users\Dhane\frontier\.venv\Scripts\python.exe`.

```powershell
# isolated environment (pycose needs cbor2's mutable containers)
C:\Users\Dhane\frontier\.venv\Scripts\python.exe -m venv C:\Users\Dhane\frontier-execution\2026-11-25\envs\cose
$PY_COSE -m pip install 'cbor2==5.6.5' 'pycose==1.1.0' 'cryptography==50.0.1' 'pytest>=8' 'pyyaml>=6.0' 'jsonschema>=4.20'

# go-cose driver
cd wt\cose\cose-cross-impl\duplicate-labels\go-driver
$env:GOFLAGS='-mod=mod'; go mod tidy
go build -o C:\Users\Dhane\frontier-execution\2026-11-25\evidence\cose\go-driver.exe .

# corpus
cd ..\duplicate-labels
$PY_COSE -B gen_fixtures.py                     # -> vectors/fixtures.jsonl   (32 fixtures)
$PY_COSE -B verify_fixtures.py                  # -> results/fixtures_verified.jsonl (32/32)
$PY_COSE -B run_matrix.py                       # -> results/matrix.jsonl / matrix.tsv (64 cells)

# normative text
$PY_CANON -B check_rfc_text.py                  # fetched RFC text vs recorded fixture vs quotes
$PY_CANON -B probe_cbor2_container_compat.py    # pycose under cbor2 6.1.4 (diagnostic)
$PY_CANON -B ..\evidence\cose\probe_cbor2_confounder.py   # 6.1.4 + container shim: pycose cells
                                                # reproduce the 5.6.5 matrix (confounder check)

# regression tests
$env:PYTHONPATH="wt\cose\src"; $env:COSE_GO_DRIVER="...\evidence\cose\go-driver.exe"
$PY_COSE -B -m pytest tests\test_cose_duplicate_labels.py -q -p no:cacheprovider      # 10 passed
$PY_CANON -B -m pytest tests\test_cose_duplicate_labels.py -q -p no:cacheprovider -rs # 7 passed, 3 skipped
```

Exact raw outputs: `evidence/cose/10-fixtures-generate.log`, `20-fixtures-verify.log`,
`30-matrix.log`, `40-pycose-cbor2-6.1.4.log`, `41-cbor2-6.1.4-container-shim.log`,
`60-rfc9052-quotes.log`, `50-env-cose-venv.txt`, `51-env-canonical-venv.txt`,
`52-go-version.txt`, `fixtures.jsonl`, `fixtures_verified.jsonl`, `matrix.jsonl`, `matrix.tsv`,
`70-table.md`, `rfc9052.txt`.

## 7. Actual outputs (summary)

- **Fixtures:** 32 generated, all deterministic (identical SHA-256 from both Python environments and
  from the committed file: `94b7112faf23b1330406e847fd54d78c28b1990a66004be710991e1ce8cba261`),
  **32/32 verified** by the raw parser and Ed25519 before any library ran.
- **Matrix:** 64 cells (32 fixtures × 2 libraries).
- **RFC text:** fixture §9 is a verbatim substring of the fetched document; all twelve quoted phrases
  found verbatim, including the two sentences that decide the empty-map question (§8.5); fixture
  provenance hash matches the fetch exactly.
- **pycose under cbor2 6.1.4:** every decode raises `TypeError: Bytes cannot be decoded as COSE
  message` (cbor2 returns tuples/frozendicts; pycose tests `isinstance(..., list)` and
  `type(phdr) is not dict`). Recorded as an environment incompatibility, not a duplicate-label
  result.
- **Confounder check (cbor2 6.1.4, container types neutralised):** with `cbor2.loads` wrapped to
  convert only `tuple`→`list` and `frozendict`→`dict`, the pycose cells reproduce the 5.6.5 run —
  `C1` verify True; `D1`, `D2`, `D4`, `D6`, `D7`, `M7` decode, collapse the header, verify True;
  `B1` verify False; `C5` verify False; `B3` verify True. No decode failures. The duplicate
  acceptance is therefore a property of pycose 1.1.0, not of cbor2 5.6.5.
- **cbor2 duplicate-key option:** 6.1.4 exposes `allow_duplicate_keys=False` and raises
  `CBORDecodeError: error decoding map: Duplicate map key: 1`; 5.6.5 rejects the keyword entirely
  (`'allow_duplicate_keys' is an invalid keyword argument`). pycose uses neither.

## 8. Results

### 8.1 Versions and configurations

| Component | Version / identity |
|---|---|
| Python (both envs) | 3.11.15 (MSC v.1944 64-bit) |
| pycose | 1.1.0 |
| cbor2 (pycose cells) | 5.6.5 (isolated venv `envs\cose`) |
| cbor2 (canonical venv, diagnostic) | 6.1.4 |
| cryptography | 50.0.1 (both envs) |
| Go | go1.27.3 windows/arm64 |
| go-cose | v1.3.0 (`h1:2/H5w8kdSpQJyVtIhx8gmwPJ2uSz1PkyWFx0idbd7rk=`) |
| fxamacker/cbor (go-cose dependency) | v2.5.0 (`h1:oHsG0V/Q6E/wqTS2O1Cozzsy69nqCiguo5Q1a1ADivE=`) |
| x448/float16 | v0.8.4 |
| Signing key | RFC 8032 §7.1 TEST 1 seed `9d61b1…7f60`, public key re-derived and asserted |
| RFC 9052 | 149 835 B, SHA-256 `01eecd7f…0a45` (fetched 2026-11-25) |

### 8.2 Fixture table

| Group | IDs | What the wire carries |
|---|---|---|
| control | C1–C5 | unique alg; unique alg+kid; split buckets; alg only unprotected; protected `a0` signed over `a0` |
| duplicate | D1–D7 | label 1 twice (same value); label 1 twice (conflict, last EdDSA); label 1 twice (conflict, last ES256); label 4 twice; label 1 twice where the **second key is encoded non-minimally** (`0x1801`); label 1 twice in the **unprotected** map; label 4 twice in the unprotected map |
| alias | A1–A3 | int `1` and tstr `"alg"` with the same value; int `1`=ES256 with tstr `"alg"`=EdDSA; tstr `"alg"` only |
| cross_bucket | X1–X4 | label 1 in both buckets (same value); label 1 in both (conflict); label 4 in both (same); label 4 in both (different) with alg only unprotected |
| rebinding | B1–B3 | transmitted duplicate label 1, **signed over the de-duplicated map**; transmitted non-minimal duplicate, signed over the canonical map; transmitted `a0`, **signed over `h''`** |
| malformed | M1–M7 | protected bstr is an integer; truncated map; bstr label; duplicate with unregistered last value; duplicate with tstr last value; duplicate kid with integer last value; **invalid first value + valid last value** |
| malformed_twin | M4t–M6t | M4/M5/M6 with the duplicate removed (attribution controls) |

Two corpus caveats that bear on how much a single cell can isolate:

- **D5 and B2 are compound.** `a20126180127` repeats label 1 by *value* but not by *bytes*
  (`0x1801` vs `0x01`), and `0x1801` for `1` is the exact non-minimal form §9's minimum-length
  bullet names (`0x01` and not `0x1801`), so those two cells carry a second, separate encoding
  question. go-cose catches them because fxamacker/cbor compares decoded key values; a
  byte-comparing duplicate detector would not. They do not isolate duplicate detection, and they do
  not need to — D1–D4, D6, D7 and M7 carry byte-identical repeated labels.
- **M7's functional control is M4t**, not a dedicated twin: `M7 = {1: 9999, 1: -8}` against
  `M4t = {1: 9999}`. The attribution is sound, but the corpus declares no `twin_of` for M7, so a
  reader of `fixtures.jsonl` has to infer the pairing.

### 8.3 Per-cell results

The verdict column (`§3/§9` in the table) is the duplicate-label verdict. It is computed for the 13
fixtures whose wire form repeats a label inside one map, and it applies **RFC 9052 §3** (MUST be
unique, MUST be rejected as malformed) with §9 as support: `NONCONFORMANT` = the library parsed and
processed it; `CONFORMANT` = the parser failed **and** the failure is attributable to the duplicate;
`REJECTED_NOT_ATTRIBUTABLE` = rejected, but the twin control shows the invalid value, not the
duplicate, caused it.

The column label in `matrix.jsonl` / `matrix.tsv` is `spec_rule = rfc9052-s9-single-map-duplicate`,
a string fixed in `run_matrix.py` before the review. It is the runner's name for "one map, repeated
label" and covers both buckets. **For D6 and D7 the duplicate is in the unprotected map, where §9's
`Sig_structure` framing is at its weakest; §3 carries those two cells alone.** The numbering of
`matrix.tsv` is unchanged; the string is annotated here rather than renamed, so the committed matrix
stays reproducible and comparable.

| Fixture | Group | Wire entries | pycose outcome | pycose alg | pycose phdr | pycose §3/§9 | go-cose outcome | go-cose alg | go-cose §3/§9 |
|---|---|---|---|---|---|---|---|---|---|
| C1 | control | 1 | ACCEPT | EdDSA | 1->1 | N/A | ACCEPT | -8 | N/A |
| C2 | control | 2 | ACCEPT | EdDSA | 2->2 | N/A | ACCEPT | -8 | N/A |
| C3 | control | 1 | ACCEPT | EdDSA | 1->1 | N/A | ACCEPT | -8 | N/A |
| C4 | control | 0 | ACCEPT | EdDSA | 0->0 | N/A | SIGNATURE_REJECTED | - | N/A |
| C5 | control | 0 | SIGNATURE_REJECTED | EdDSA | 0->0 | N/A | SIGNATURE_REJECTED | - | N/A |
| D1 | duplicate | 2 | **ACCEPT** | EdDSA | 2->1 | **NONCONFORMANT** | DECODE_REJECT | - | CONFORMANT |
| D2 | duplicate | 2 | **ACCEPT** | EdDSA | 2->1 | **NONCONFORMANT** | DECODE_REJECT | - | CONFORMANT |
| D3 | duplicate | 2 | VERIFY_REJECT | Es256 | 2->1 | **NONCONFORMANT** | DECODE_REJECT | - | CONFORMANT |
| D4 | duplicate | 3 | **ACCEPT** | EdDSA | 3->2 | **NONCONFORMANT** | DECODE_REJECT | - | CONFORMANT |
| D5 | duplicate | 2 | **ACCEPT** | EdDSA | 2->1 | **NONCONFORMANT** | DECODE_REJECT | - | CONFORMANT |
| D6 | duplicate | 0 | **ACCEPT** | EdDSA | 0->0 | **NONCONFORMANT** | DECODE_REJECT | - | CONFORMANT |
| D7 | duplicate | 1 | **ACCEPT** | EdDSA | 1->1 | **NONCONFORMANT** | DECODE_REJECT | - | CONFORMANT |
| A1 | alias | 2 | ACCEPT | EdDSA | 2->1 | N/A | ACCEPT | -8 | N/A |
| A2 | alias | 2 | **ACCEPT** | EdDSA | 2->1 | N/A | SIGNATURE_REJECTED | -7 | N/A |
| A3 | alias | 1 | ACCEPT | EdDSA | 1->1 | N/A | SIGNATURE_REJECTED | - | N/A |
| X1 | cross_bucket | 1 | VERIFY_REJECT | - | 1->1 | N/A | ACCEPT | -8 | N/A |
| X2 | cross_bucket | 1 | VERIFY_REJECT | - | 1->1 | N/A | ACCEPT | -8 | N/A |
| X3 | cross_bucket | 2 | ACCEPT | EdDSA | 2->2 | N/A | ACCEPT | -8 | N/A |
| X4 | cross_bucket | 1 | ACCEPT | EdDSA | 1->1 | N/A | SIGNATURE_REJECTED | - | N/A |
| B1 | rebinding | 2 | SIGNATURE_REJECTED | EdDSA | 2->1 | **NONCONFORMANT** | DECODE_REJECT | - | CONFORMANT |
| B2 | rebinding | 2 | SIGNATURE_REJECTED | EdDSA | 2->1 | **NONCONFORMANT** | DECODE_REJECT | - | CONFORMANT |
| B3 | rebinding | 0 | ACCEPT | EdDSA | 0->0 | N/A | SIGNATURE_REJECTED | - | N/A |
| M1 | malformed | 0 | DECODE_REJECT | - | 0->0 | N/A | DECODE_REJECT | - | N/A |
| M2 | malformed | 0 | DECODE_REJECT | - | 0->0 | N/A | DECODE_REJECT | - | N/A |
| M3 | malformed | 1 | VERIFY_REJECT | None | 1->1 | N/A | DECODE_REJECT | - | N/A |
| M4 | malformed | 2 | DECODE_REJECT | - | 2->0 | REJECTED_NOT_ATTRIBUTABLE | DECODE_REJECT | - | CONFORMANT |
| M5 | malformed | 2 | DECODE_REJECT | - | 2->0 | REJECTED_NOT_ATTRIBUTABLE | DECODE_REJECT | - | CONFORMANT |
| M6 | malformed | 3 | DECODE_REJECT | - | 3->0 | REJECTED_NOT_ATTRIBUTABLE | DECODE_REJECT | - | CONFORMANT |
| M7 | malformed | 2 | **ACCEPT** | EdDSA | 2->1 | **NONCONFORMANT** | DECODE_REJECT | - | CONFORMANT |
| M4t | malformed_twin | 1 | DECODE_REJECT | - | 1->0 | N/A | SIGNATURE_REJECTED | 9999 | N/A |
| M5t | malformed_twin | 1 | DECODE_REJECT | - | 1->0 | N/A | SIGNATURE_REJECTED | - | N/A |
| M6t | malformed_twin | 2 | DECODE_REJECT | - | 2->0 | N/A | DECODE_REJECT | - | N/A |

Outcome counts: **pycose** ACCEPT 17, SIGNATURE_REJECTED 3, VERIFY_REJECT 4, DECODE_REJECT 8.
**go-cose** ACCEPT 7, SIGNATURE_REJECTED 8, DECODE_REJECT 17.

### 8.4 The duplicate-label result (§3 primary, §9 supporting)

13 fixtures repeat a label inside one map (D1–D7, B1, B2, M4–M7). The rule they test is RFC 9052
§3 — *"Labels in each of the maps MUST be unique. When processing messages, if a label appears
multiple times, the message MUST be rejected as malformed"* — which is unconditional for messages
and covers both buckets. §9's *"MUST NOT parse and process"* is cited as support, and independently
carries the two fixtures whose duplicate is in the unprotected map (D6, D7).

| | pycose 1.1.0 + cbor2 5.6.5 | go-cose v1.3.0 |
|---|---|---|
| decoded and processed (§3/§9 NONCONFORMANT) | **10 / 13** (D1–D7, B1, B2, M7) | **0 / 13** |
| — of those 10, `verify_signature()` returned `True` | **7** (D1, D2, D4, D5, D6, D7, M7) | 0 |
| — of those 10, verification raised | 1 (D3) | 0 |
| — of those 10, verification returned `False` | 2 (B1, B2) | 0 |
| rejected, attributable to the duplicate (§3/§9 CONFORMANT) | 0 | **13 / 13** |
| rejected, not attributable (no credit either way) | 3 (M4, M5, M6) | 0 |

The two counts answer different questions and are kept apart deliberately: **10/13** is the
parse-and-process count that the §3/§9 MUST-reject forbids; **7/13** is the subset that additionally
produced a genuine Ed25519 acceptance (`EdDSA.verify` wraps `cryptography`'s
`Ed25519PublicKey.verify` and returns a real bool, so a `True` is a signature acceptance, not a
default). D3 parses and then raises `AttributeError: 'OKPKey' object has no attribute 'y'` because
its last-wins algorithm is ES256 and pycose does not validate key type against algorithm; B1/B2
parse and correctly fail verification because their signatures cover a de-duplicated map.

**pycose decode path:** `cbor2.loads(received)` (`messages/cosemessage.py:55`) produces a
`CBORTag(18, [...])`; `CoseBase.__init__` then does `phdr = cbor2.loads(phdr_encoded)`
(`messages/cosebase.py:35`). cbor2 collapses the repeated key to its **last** value — measured
directly: `cbor2.loads(a201270127) == {1: -8}`. `_parse_header` (`cosebase.py:163-171`) iterates the
already-collapsed dict, so by the time pycose sees the header the second entry no longer exists.
No option in pycose's API changes this, and `cbor2.loads` inside pycose is called without a
duplicate-detecting hook. This is neither of the two mechanisms §9 names: the parser does not
fail, and it does not pass all keys to the application.

**pycose verify path:** `CoseBase.phdr_encoded` returns `self._phdr_encoded` untouched
(`cosebase.py:125-138`), which for a decoded message is the **received** protected bytes
(`cosebase.py:52`); `CosemMessage._base_structure` (`cosemessage.py:149-156`) puts those bytes in
`Sig_structure`. So pycose binds the signature to the duplicated map correctly *and* parses it
lossily — the verified algorithm comes from the collapsed header (last entry).

Direct evidence of last-wins in the accepted result:
D2 = `{1: -7 (ES256), 1: -8 (EdDSA)}` → pycose's effective algorithm is **EdDSA**, `verify_signature()`
returns **True**. D3 = the same two entries in the other order → effective **ES256**, and
verification raises. The message's meaning is decided by map order.

M7 is the sharpest collapse evidence: `{1: 9999 (unregistered), 1: -8}` — pycose accepts. The
invalid first entry is not merely ignored, it is invisible: the same value without the duplicate
(M4t) is rejected at decode.

**go-cose:** `DecOptions{DupMapKey: cbor.DupMapKeyEnforcedAPF}` (`cbor.go:41-43`);
`Headers.UnmarshalFromRaw` decodes both header buckets with that mode (`headers.go:383-392`).
All 13 duplicate-bearing fixtures fail at `UnmarshalCBOR`, each with an error naming the label and
its map index:

- protected header, key `"1"`: D1, D2, D3, D5, B1, B2, M4, M5, M7 —
  `cbor: invalid protected header: cbor: found duplicate map key "1" at map element index 1`;
- protected header, key `"4"`: D4 and M6 —
  `cbor: found duplicate map key "4" at map element index 2` (the duplicate-`kid` fixtures);
- unprotected header, key `"1"`: D6 —
  `cbor: invalid unprotected header: cbor: found duplicate map key "1" at map element index 1`;
- unprotected header, key `"4"`: D7 —
  `cbor: invalid unprotected header: cbor: found duplicate map key "4" at map element index 1`.

That is §9's first mechanism (the parser fails) and §3's MUST-reject, for both buckets.
Its `Sig_structure` is likewise built from the received protected bytes (`MarshalProtected` returns
`RawProtected`, `headers.go:365-372`; `toBeSigned` at `sign1.go:156-185`), verified by the
`tbs_equals_raw_basis = true` column in `matrix.tsv` for every decoded fixture whose protected map is
non-empty. (For decode-rejected cells that column reads `False` because no `Sig_structure` was
observed — `"" != basis` — not because different bytes were observed. For a zero-length protected
bstr the two bases coincide, so the column cannot discriminate there either.)

### 8.5 Lossy decoding vs verifier signature binding (H4)

The two are independent, and the matrix separates them.

- **pycose collapses headers but binds raw bytes.** `tbs_equals_raw_basis = true` on every decoded
  fixture whose parsed header map is non-empty, including all duplicates (D1–D7, M7, B1, B2). The
  rebinding fixtures B1/B2 (transmitted duplicate, signed over the de-duplicated map) therefore
  **fail** verification — pycose is **not** rebindable in the tested direction. The lossiness
  affects *policy* (which `alg` the application reads), not signature validation.
- **The empty protected map (`a0` vs `h''`) is a separate, unresolved question — not a deviation.**
  For `a0`, `phdr` decodes to `{}`, `len(self.phdr) == 0`, and `_base_structure` puts `b''` in
  `Sig_structure` instead of the received `a0` (`cosemessage.py:149-156`). Measured both ways:
  C5 (transmits `a0`, signed over `a0`) → **SIGNATURE_REJECTED**; B3 (transmits `a0`, signed over
  `h''`) → **ACCEPT**. The earlier revision of this report called that a §3 acceptance deviation.
  **That characterisation is withdrawn.** RFC 9052 §3 says of the zero-length byte string:

  > The zero-length byte string encoding is preferred, because it is both
  > shorter and the version used in the serialization structures for
  > cryptographic computation.

  and §4.4 says of `Sig_structure` field 2:

  > If there are no protected attributes, a zero-length byte string is used.

  On those two sentences a sender with an empty protected map puts `h''` in `Sig_structure`
  whether the body transmits `h''` or `a0`, and a recipient computes over `h''`. That is exactly
  pycose's normalisation. Under that reading **C5 is a non-conformant sender** and pycose's
  rejection of it is correct; **B3 is the conformant encoding** and pycose's acceptance is correct;
  the questionable side becomes go-cose's preservation of `a0` in `Sig_structure`. The opposite
  reading — the received bstr is always the signed content — is defensible only by setting those
  two sentences aside.

  Status: **unresolved, and most likely resolved in pycose's favour.** It is not a §3 violation by
  pycose on the text quoted here, and no finding should be raised on it without an end-to-end
  adjudication on a stack that can verify an `a0`-encoded message (go-cose masks every such cell
  behind `algorithm not found`). It is outside the 13 duplicate-bearing fixtures and does not touch
  the duplicate-label verdict.
- **go-cose preserves `a0`:** `tbs_equals_raw_basis = true` on C5 and B3 (`41a0` in `Sig_structure`).
  Its C5/B3 rejections are caused by `alg` living only in the unprotected header — see §8.7 — so
  go-cose is not a usable reference for the `a0` question either way.

### 8.6 `1` vs `"alg"` (H3)

Different labels, so neither §3's nor §9's duplicate sentence applies. The implementations
nevertheless disagree, and one of them lets an unregistered label decide the algorithm:

- **pycose** maps tstr labels through `fullname.upper()` (`utils.py:_CoseAttribute.from_id`), and
  `Algorithm.fullname == "ALG"`, so `"alg"` resolves to the **same header attribute as int 1**.
  `{1: -7, "alg": -8}` (A2) therefore collapses to one entry and the effective algorithm is
  **EdDSA** — verification **succeeds** with an Ed25519 key even though the registered label `1`
  says ES256. A3 shows the tstr alone is accepted as `alg`.
- **go-cose** keeps both map entries (`{"alg":-8, 1:ES256}` in the driver's rendering) and
  `ProtectedHeader.Algorithm()` reads only label 1, so A2 fails with
  `algorithm mismatch: verifier EdDSA: header ES256`, and A3 fails with `algorithm not found`.
  This is the reading that matches §1.5 and Table 3: label 1 is the registered `alg`; a tstr label
  is a different label.

Neither behaviour is a §9 duplicate violation. The pycose behaviour is a cross-label aliasing hazard
with no clause forbidding it; it is reported as a divergence, not as a violation.

### 8.7 Cross-bucket duplicates (H5) and other policy differences

- **X1/X2 (label 1 in both buckets):** pycose raises
  `CoseException: MALFORMED: different values for the same header parameters in the header buckets`
  from `get_attr` (`cosebase.py:61-81`) — enforced, although the message says "different values"
  even when the values are identical (X1). go-cose **accepts** both, using the protected value and
  ignoring the unprotected one. §3 makes this a SHOULD, so go-cose's silence is not a violation.
- **X3/X4 (label 4 in both buckets):** neither library checks `kid` duplication across buckets;
  both accept X3. This is the case where the §3 SHOULD is simply not implemented by either.
- **Unprotected `alg` (C4/C5/X4/B3):** pycose accepts and verifies using the unprotected `alg`
  (C4, X4, B3). go-cose refuses with `algorithm not found`, because
  `ensureVerificationAlgorithm` consults only `Protected` (`headers.go:428-441`). That is a
  verification-policy difference: §3 says attributes come from the protected bucket first and from
  the unprotected bucket only if absent, and §3.1 says `alg` MUST be authenticated where possible —
  it does not require a verifier to accept an unauthenticated `alg`. **go-cose's C5/B3 cells are
  masked by this policy**, so they carry no evidence about `a0`; the `a0` question is measured at
  the `Sig_structure` level (`tbs_equals_raw_basis`) instead.
- **Malformed label type (M3):** go-cose rejects the bstr label at decode
  (`cbor: header label: require int / tstr type`, `headers.go:667-690`), which is §1.5's first
  permitted response. pycose accepts it as an unknown attribute and then crashes in verification
  with `AttributeError: 'NoneType' object has no attribute 'verify'` — §1.5 allows failing, but an
  `AttributeError` is not a designed failure.

## 9. Files created / changed

All changes are uncommitted in `wt\cose` (branch `exec/2026-11-25-cose`). Patch:
`C:\Users\Dhane\frontier-execution\2026-11-25\reports\cose.patch`.

New directory `cose-cross-impl/duplicate-labels/`:

| File | Purpose |
|---|---|
| `raw_cbor.py` | duplicate-preserving CBOR encoder/decoder |
| `gen_fixtures.py` | 32-fixture corpus, Ed25519 signing, `vectors/fixtures.jsonl` |
| `verify_fixtures.py` | pre-library verification gate, `results/fixtures_verified.jsonl` |
| `adapters/pycose_adapter.py` | pycose decode/verify observations |
| `adapters/go_cose_adapter.py` | go-cose driver wrapper |
| `go-driver/main.go`, `go.mod`, `go.sum` | go-cose v1.3.0 probe (module pinned and hashed) |
| `run_matrix.py` | 64-cell matrix, `results/matrix.jsonl`, `results/matrix.tsv` |
| `check_rfc_text.py` | verifies quotations against fetched RFC and recorded fixture |
| `probe_cbor2_container_compat.py` | records pycose's cbor2 6.x incompatibility |
| `vectors/fixtures.jsonl`, `results/*.jsonl`, `results/*.tsv` | generated artifacts |

New test: `tests/test_cose_duplicate_labels.py` (10 tests).

Nothing else in the repository was modified. No commit, push, fetch, or merge was performed;
`C:\Users\Dhane\frontier` was not touched.

**Build products and cleanup.** The compiled driver (`go-driver.exe`, ≈5.35 MB) was deleted after
the final run; `evidence/cose` went from 5.38 MB to 0.28 MB (the remainder is the fetched RFC text
and the JSON/TSV artifacts). Rebuild the driver with the `go build` line in §13 — the Go module cache
retains go-cose v1.3.0, so no network is needed. The isolated venv `envs\cose` (58.04 MB) is left in
place because the operation contract designates `envs\<mission>` for exactly this purpose; it is
disposable and outside the repository. The confounder probe lives in `evidence/cose/`
(`probe_cbor2_confounder.py`, log `41-cbor2-6.1.4-container-shim.log`) rather than in the patch, so
the reproducible corpus code is unchanged by the review revision.

## 10. Test status

| Command | Environment | Result |
|---|---|---|
| `pytest tests/test_cose_duplicate_labels.py -q` | `envs\cose` (pycose+cbor2 5.6.5, driver present) | **10 passed** |
| `pytest tests/test_cose_duplicate_labels.py -q -rs` | canonical venv (cbor2 6.1.4, no driver) | **7 passed, 3 skipped** (2 × pycose container incompatibility, 1 × no driver) |

The tests assert the corpus properties that a future edit could silently destroy: the public key is
derived; the committed vectors reproduce; every fixture passes the raw-parser gate; the
duplicate-bearing fixtures really carry a repeated label (the "inert axis" defect that
`fnd-2026-0013`/`rev-2026-0018` recorded for the CBOR cohort); rebinding fixtures do not verify over
the transmitted bytes; and the pycose cell is what was measured.

The repository's full suite was **not** run (out of scope for this mission; the new file only adds
tests and adds no import to any existing module).

## 11. Limitations and threats to validity

1. **pycose needed an isolated environment — and the confounder was neutralised, not assumed away.**
   The canonical venv's cbor2 6.1.4 returns tuple/frozendict, and pycose 1.1.0 raises
   `TypeError: Bytes cannot be decoded as COSE message` for *every* message, so the cells were
   measured with cbor2 5.6.5. That alone would leave open the possibility that 5.6.5's duplicate
   semantics caused the result. It does not: with `cbor2.loads` wrapped under 6.1.4 to convert only
   the container types, pycose reproduces the 5.6.5 cells exactly (§7,
   `probe_cbor2_confounder.py`). Both versions collapse a repeated key last-wins, and 6.1.4's own
   `allow_duplicate_keys=False` path — which pycose does not use — is the conformant one.
2. **Two implementations, one of them Go.** §3/§9 conformance is shown for pycose and go-cose only.
   Nothing here says anything about cose-c, cose-java, coset, cose-rust, or any other stack.
3. **go-cose's `a0` behaviour is not measured end-to-end.** Its verifier rejects messages whose
   `alg` is only in the unprotected header, which masks C5/B3. Only the `Sig_structure` observation
   (`a0` preserved) is available for those cells.
4. **The empty-map question is unresolved, and this report no longer takes a side** (§8.5). RFC 9052
   §3's "version used in the serialization structures for cryptographic computation" and §4.4's "If
   there are no protected attributes, a zero-length byte string is used" favour pycose's `b''`
   normalisation; the opposite reading is defensible only by disregarding both sentences. Neither
   implementation can settle it here: pycose's acceptance/rejection follows its normalisation, and
   go-cose never reaches signature verification on those cells.
5. **`MUST NOT parse and process` is applied at the verify call.** I treat a successful decode plus
   an algorithm resolution as "parsed and processed". An application *can* defend itself:
   `msg.phdr_encoded` returns the received protected bytes verbatim (`a201270127` for D1, measured),
   so a caller that re-parses that bstr can detect the duplicate. The accurate statement is therefore
   narrower than an earlier revision of this report made it: **pycose implements neither of the two
   enforcement mechanisms §9 names, and nothing in its API signals that a duplicate may be
   present** — an application can only comply by independently re-parsing the input it already
   holds. For the unprotected map there is no raw accessor at all (`uhdr_encoded` returns the
   collapsed `self._uhdr`), so D6/D7 are invisible through the API; only the caller's original bytes
   remain.
6. **Rule attribution.** §3's MUST-reject is unconditional for messages and is the primary citation
   here. §9's first bullet scopes "the restriction" to the encoding of `Sig_structure`,
   `Enc_structure` and `MAC_structure`, so whether its duplicate sentence is confined by that bullet
   is arguable; §9 is cited as support, and D6/D7 (unprotected-map duplicates) rest on §3 alone.
   D5/B2 also use the non-minimal key encoding `0x1801` that §9's minimum-length bullet names
   explicitly, which is a second encoding question in the same two cells (§8.2).
7. **Some cells cannot isolate the axis they are labelled with.** D5/B2 repeat a label by value but
   not by bytes, and carry a non-minimal key encoding as well (§8.2); M7's control is M4t rather
   than a declared twin. The isolating evidence is D1–D4, D6, D7.
8. **One key, one curve, one algorithm.** All fixtures are Ed25519/EdDSA. An `alg`-conflict fixture
   whose effective algorithm is EC2 exposes a different pycose code path (D3 crashes with
   `AttributeError: 'OKPKey' object has no attribute 'y'`); that path is recorded but not explored.
9. **The corpus is small (32 fixtures).** It is designed to discriminate the cases in the brief, not
   to fuzz. Determinism is asserted, so re-running is exact.
10. **No independent reproduction yet.** These are my measurements; the promotion ladder requires an
    independent, adversarial pass before any of this becomes `verified`. (A review of the first
    revision exists — `reviews/cose-review.md` — and this revision responds to it, but a reviewer
    checking the corrected report is a separate step.)

## 12. Unresolved questions

1. Does a pycose that plumbs `cbor2.loads(..., allow_duplicate_keys=False)` — available in cbor2
   6.1.4, absent in 5.6.5 — reject the corpus's duplicate fixtures? The conformant path exists in
   the dependency; this pycose does not use it. Untested.
2. Which duplicate does the Python ecosystem generally keep — is last-wins universal across
   cbor2 5.x/6.x for *nested* maps too? Only the header maps were tested.
3. How should the empty protected map be handled end-to-end? Requires a stack that verifies an
   `a0`-encoded message without masking it behind an `alg`-location policy (§8.5, §11.4).
4. Would a first-wins decoder (none available locally) accept D2 with ES256 and thus produce a
   second, mutually incompatible interpretation of the same signed bytes? Demonstrated only as an
   interpretation of the wire data, not with a library.
5. Is go-cose's cross-bucket silence (X1–X4) intentional? `headers.go` has no cross-bucket check;
   the intent is not documented in the source I read.

## 13. Reproduction instructions

```powershell
$env:PYTHONDONTWRITEBYTECODE="1"
$PY     = "C:\Users\Dhane\frontier-execution\2026-11-25\envs\cose\Scripts\python.exe"  # cbor2 5.6.5
$PY_CAN = "C:\Users\Dhane\frontier\.venv\Scripts\python.exe"                          # cbor2 6.1.4
# recreate the isolated venv if absent:
# C:\Users\Dhane\frontier\.venv\Scripts\python.exe -m venv ...\envs\cose
# $PY -m pip install cbor2==5.6.5 pycose==1.1.0 cryptography==50.0.1 pytest pyyaml jsonschema

cd C:\Users\Dhane\frontier-execution\2026-11-25\wt\cose\cose-cross-impl\duplicate-labels
$PY -B gen_fixtures.py          # expect: 32 fixtures, identical SHA-256 94b7112f…a261
$PY -B verify_fixtures.py       # expect: 32/32 verified
$PY -B run_matrix.py            # expect: 64 cells; pycose 10 NONCONFORMANT / 3 NOT_ATTRIBUTABLE,
                                #         go-cose 13 CONFORMANT

# go-cose (needs network for the module the first time; module cache persists)
cd go-driver; $env:GOFLAGS='-mod=mod'; go mod tidy
go build -o C:\Users\Dhane\frontier-execution\2026-11-25\evidence\cose\go-driver.exe .
# the adapter looks for that path by default, or set $env:COSE_GO_DRIVER
cd ..

# normative text, and the review follow-up that neutralises the cbor2 6.x container mismatch
$PY_CAN -B check_rfc_text.py                     # quotations vs the fetched RFC
$PY_CAN -B probe_cbor2_container_compat.py       # pycose under 6.1.4 without the shim (diagnostic)
$PY_CAN -B ..\..\..\evidence\cose\probe_cbor2_confounder.py   # with the shim: reproduces the matrix
```

The regression-test commands and their expected results are in §6; the outcomes are in §10.

The single manual check that reproduces the headline result without the harness (run inside
`cose-cross-impl/duplicate-labels/` with the pycose venv; the key is imported, not retyped, because a
hand-transcribed key silently turns a control cell into a false result):

```python
import json, sys
sys.path.insert(0, ".")
from gen_fixtures import ED25519_PUB_EXPECTED
from pycose.keys import OKPKey
from pycose.keys.curves import Ed25519
from pycose.messages import Sign1Message

fixtures = [json.loads(line) for line in open("vectors/fixtures.jsonl", encoding="utf-8")]
d1 = next(fixture for fixture in fixtures if fixture["fixture_id"] == "D1")
msg = Sign1Message.decode(bytes.fromhex(d1["message_hex"]))
msg.key = OKPKey(crv=Ed25519, x=ED25519_PUB_EXPECTED)
assert msg.verify_signature() is True            # signature valid over a201270127
assert msg.phdr_encoded.hex() == "a201270127"    # received bytes kept for Sig_structure
assert len(msg.phdr) == 1                        # two wire entries collapsed to one
```

## 14. Recommended next action

1. **Review this revision.** The first revision's substantive error — calling pycose's empty-map
   normalisation a §3 deviation — is withdrawn in §8.5 and no longer supports any finding. What a
   reviewer should now attack is the narrower claim: (a) that §3's MUST-reject is the right primary
   rule for both buckets, and (b) that pycose implements neither of §9's two mechanisms (limitation 5
   now concedes that an application *can* re-parse `phdr_encoded`, so the claim is about the library,
   not about what a defender could build).
2. **Add a third implementation** (coset, or cose-c via CI) to test whether silent last-wins is a
   Python-ecosystem property or a pycose-specific one. The corpus and the adapter interface are
   ready; only a driver is needed.
3. **Test the conformant path the dependency already offers:** a pycose whose `cbor2.loads` call
   passes `allow_duplicate_keys=False` (present in cbor2 6.1.4, absent in 5.6.5). If that rejects the
   corpus, the fix is a one-line dependency-level change and the finding becomes actionable rather
   than merely observational.
4. **Do not raise an `a0` finding.** The question is unresolved and most likely resolved in pycose's
   favour (§8.5); settling it needs a stack that verifies an `a0`-encoded message end-to-end, which
   neither library here does. Record it as an open question only.
5. **Do not promote this to `verified`** on the strength of this report alone: it is one worker's
   measurement against two libraries. Independent reproduction is a prerequisite, and the promotion
   gate is a separate, deterministic step.



