# Independent review — COSE duplicate labels (SYN-08)

**Reviewer role:** adversarial, non-synthesizer, read-only.
**Worktree reviewed:** `C:\Users\Dhane\frontier-execution\2026-11-25\wt\cose` (branch `exec/2026-11-25-cose`, HEAD `f961b7d`).
**Report reviewed:** `C:\Users\Dhane\frontier-execution\2026-11-25\reports\cose.md`.
**Date:** 2026-11-25. **Host:** Windows, x86-64.
**Environments:** canonical `C:\Users\Dhane\frontier\.venv` (cbor2 6.1.4, pycose 1.1.0) and the mission venv
`...\envs\cose` (cbor2 5.6.5, pycose 1.1.0, cryptography 50.0.1), both used read-only with `-B` and
`PYTHONDONTWRITEBYTECODE=1`. Nothing was installed, edited, committed, pushed, or fetched.
`git status --porcelain` in the worktree before and after this review: the same two untracked
additions (`cose-cross-impl/duplicate-labels/`, `tests/test_cose_duplicate_labels.py`); no
modification to any tracked file, no `__pycache__`/`.pytest_cache` created.

---

## Verdict

**REVISE.**

The headline result is **independently reproduced and stands**: pycose 1.1.0 + cbor2 5.6.5
decodes and processes a `COSE_Sign1` whose protected or unprotected map repeats a label, and
go-cose v1.3.0 refuses all thirteen such messages at decode with an explicit duplicate-key error.
I rebuilt the corpus, re-parsed all 32 fixtures with a CBOR decoder I wrote for this review, re-ran
all 32 pycose cells and all 32 go-cose cells (the latter twice: once with the mission driver rebuilt
from source, once with a Go probe of my own), verified every signature under
`cryptography` 50.0.1, and checked every quotation against the fetched RFC.

Three things keep this from PASS, one of them substantive:

1. **The `a0`/`b''` claim in §8.5 is not supported by the RFC text and is probably backwards.**
   RFC 9052 §3 says the zero-length byte string is "the version used in the serialization
   structures for cryptographic computation", and §4.4 says "If there are no protected attributes,
   a zero-length byte string is used." The report quotes the "Recipients MUST accept both" sentence
   but omits both of those, and calls pycose's `b''` substitution "a §3 acceptance deviation". On
   the primary text, C5 (transmits `a0`, signs over `a0`) is a *non-conformant sender* and
   pycose's rejection of it is correct; B3 (transmits `a0`, signs over `h''`) is correct sender
   behaviour and pycose's acceptance of it is correct. Recommendation 3 in §14 of the report
   ("record the a0 finding separately") would propagate an error into a new finding.
2. **Limitation 4 overstates the "no application-level check is possible" claim.**
   `msg.phdr_encoded` returns the received protected bytes verbatim (`a201270127` for D1, measured),
   so a pycose-based application *can* re-parse and reject protected-map duplicates, and the caller
   always holds the original message bytes. The accurate statement is narrower: pycose implements
   neither of §9's two enforcement mechanisms, and nothing in its API signals that a duplicate may
   be present.
3. **Section attribution.** The verdict is labelled "§9 nonconformance", but §9's own scope bullet
   ("The restriction applies to the encoding of the Sig_structure, the Enc_structure, and the
   MAC_structure") makes that arguable, while §3's "the message MUST be rejected as malformed" is
   not arguable at all. The report notes this in §11.5, but the status line, the section heading and
   §8.4 still lead with §9. Lead with §3; keep §9 as supporting.

Nothing below overturns the central result. The corpus is real, the signatures are valid, the
duplicate-bearing fixtures really carry repeated labels, and the twin controls do the job the
report says they do.

---

## 1. What was re-run

All scratch output went to `...\evidence\cose-review\` (outside the worktree, outside the mission's
`evidence/cose`).

| Step | Command | Result |
|---|---|---|
| Fixture regeneration | `python -B gen_fixtures.py --out <scratch>\fixtures_regen.jsonl` (mission venv) | 32 fixtures, SHA-256 `94b7112f…a261`, identical to the committed file |
| Same, canonical venv | `python -B gen_fixtures.py --out %TEMP%\fixtures_canon.jsonl` | same SHA-256 |
| Independent fixture audit | my own from-scratch CBOR decoder + Ed25519 verify | 32/32 structurally sound, 32/32 signatures valid over the declared basis |
| All pycose cells | my own harness calling `Sign1Message.decode` / `get_attr(Algorithm)` / `verify_signature` | every outcome and every `Sig_structure` reproduces the matrix |
| go-cose, mission driver | driver rebuilt from `go-driver/` source in scratch (`go build`, offline module cache) | 32/32 cells reproduce the matrix |
| go-cose, my own probe | ~70-line `main.go` written for this review against go-cose v1.3.0 | 32/32 outcomes identical, including the 13 duplicate rejections |
| RFC text | `Get-FileHash`, quote membership test | 149 835 B, SHA-256 `01eecd7f…0a45`, all report quotations verbatim |
| Mission tests | `pytest tests\test_cose_duplicate_labels.py -q -p no:cacheprovider` | 10 passed (mission venv, driver present); 7 passed / 3 skipped (canonical) |

The reported version table is accurate: pycose 1.1.0, cbor2 5.6.5 (mission venv) / 6.1.4
(canonical), cryptography 50.0.1, go-cose v1.3.0 (`h1:2/H5w8kdSpQJyVtIhx8gmwPJ2uSz1PkyWFx0idbd7rk=`,
matches `go.sum`), fxamacker/cbor v2.5.0 (`h1:oHsG0V/Q6E/wqTS2O1Cozzsy69nqCiguo5Q1a1ADivE=`,
matches `go.sum`), go1.27.3 windows/arm64.

---

## 2. Normative text (task 1) — PASS

- `evidence/cose/rfc9052.txt` is 149 835 bytes, SHA-256
  `01eecd7f646537600e7aad665b1fa581ce6ec33dae4ef4add0997aaf38cd0a45`; both match the report and
  `tools/fixtures/rfc_sections.yaml` (`body_bytes`, `body_sha256`).
- Every quotation in the report appears verbatim in that file under whitespace normalisation and
  de-hyphenation: the §9 third bullet, the whole §3 label paragraph, the §1.5 label-type sentence
  (including the RFC's own "the presence a label" typo), `label = int / tstr`, the §4.4 field-2
  sentence, the "Recipients MUST accept both…" sentence and the re-encoding sentence. I checked
  them with my own normaliser, not with `check_rfc_text.py`.
- §9 is quoted correctly and in full, including the sentence that offers exactly two enforcement
  mechanisms ("parsers that will fail the parse step" or "parsers that will pass all keys to the
  application"). One nuance: "can enforce … by" describes two *sufficient* mechanisms, not a
  closed list; the report's "defines exactly two conformant enforcement strategies" is a slightly
  stronger reading than the text. It does not matter here, because pycose does neither.

**Omitted text that does matter** (see §7.1): §3 also says the zero-length byte string "is both
shorter and the version used in the serialization structures for cryptographic computation", and
§4.4 field 2 continues "If there are no protected attributes, a zero-length byte string is used."
The report quotes §4.4 field 2 and truncates exactly the sentence that decides the `a0` question.

---

## 3. The corpus and the matrix (task 2) — PASS

**Fixtures.** 32 lines; hash reproduces byte-for-byte from the generator in both Python
environments. I parsed every message with an independent decoder (definite lengths, ordered map
pairs, trailing-byte rejection) and checked:

- all 32 are `#6.18([bstr, map, bstr, bstr])` with the declared protected/payload bytes;
- all 32 Ed25519 signatures verify over the declared signing basis;
- B1, B2, B3 verify over the declared basis and **not** over the transmitted protected bytes
  (so the rebinding group is not inert);
- label repeats by decoded value: D1–D5, B1, B2, M4–M7 in the protected map (11) and D6, D7 in the
  unprotected map (2) — 13, as the report counts. Raw audit: `audit.log`.

**Matrix.** 64 rows in both `matrix.jsonl` and `matrix.tsv`. I recomputed the wire-derived
`Sig_structure` basis myself and compared it with the libraries' reported `Sig_structure` and with
`tbs_equals_raw_basis`: **0 disagreements over 64 cells**. The column does what the report claims
for every decoded cell.

**Twin controls.** Correctly constructed and correctly used. M4t/M5t/M6t carry the same invalid
value with the duplicate removed; pycose fails all three, so M4/M5/M6 are `REJECTED_NOT_ATTRIBUTABLE`
and earn no credit. go-cose additionally emits `found duplicate map key` for M4/M5/M6, and its
twins behave differently (M4t/M5t decode, M6t does not), so the attribution is direct, not
inferred from the error string alone.

**Two corpus caveats the report does not state:**

- **D5 and B2 are compound.** `a20126180127` repeats label 1 by *value* but not by *bytes*
  (`0x1801` vs `0x01`; my audit prints `bdup=0`). They also violate §9's minimum-length encoding
  rule independently of the duplicate question. go-cose catches them because fxamacker/cbor
  compares decoded key values. They can't isolate duplicate detection, though D1–D4/D6/D7/M7 make
  that unnecessary.
- **M7's control is M4t**, not a dedicated twin (`M7 = {1: 9999, 1: -8}` vs `M4t = {1: 9999}`).
  Functionally correct and the report's point is made, but the corpus table does not label it.

**No inert axis.** Unlike the earlier CBOR cohort's defect, every "duplicate" fixture really
carries a repeat on the wire; I confirmed this independently rather than trusting
`test_duplicate_fixtures_carry_a_repeated_label_on_the_wire`.

---

## 4. pycose 1.1.0 (tasks 3, 4) — result confirmed, counts need one precision

Re-ran all 32 cells in the isolated venv. Every decode result, effective header length, algorithm,
error string and `Sig_structure` reproduces `matrix.tsv` exactly. Breakdown of the 13
duplicate-bearing fixtures:

| Subset | Fixtures | pycose behaviour |
|---|---|---|
| parsed **and** `verify_signature() is True` | D1, D2, D4, D5, D6, D7, M7 | **7** |
| parsed, verification raises | D3 (`AttributeError: 'OKPKey' object has no attribute 'y'`) | 1 |
| parsed, signature returns False | B1, B2 | 2 |
| decode rejects, twin also rejects | M4, M5, M6 | 3 |

So **10/13 are parsed and processed** (as the report's table says) but **7/13, not 10/13, return
`True`**. The report never says otherwise; the wording of the task brief bundles the two, and the
distinction should be kept explicit in any downstream artifact.

The mechanism claims are correct against the installed source: `cosemessage.py:55`
(`cbor2.loads(received)`), `cosebase.py:35` (`phdr = cbor2.loads(phdr_encoded)`),
`cosebase.py:52` (`self._phdr_encoded = phdr_encoded`), `phdr_encoded` returns the received bytes
untouched (125–138), `_base_structure` puts them in `Sig_structure` (149–156), `get_attr` raises
when an attribute is in both buckets (61–81), `_parse_header` iterates the already-collapsed dict
(161–171), `utils.from_id` upper-cases string labels and looks them up by `fullname`
(`Algorithm.fullname == "ALG"`, verified), and `EdDSA.verify` wraps
`cryptography`'s `Ed25519PublicKey.verify` and returns a real bool — so a `True` is a genuine
signature acceptance, not a default or a swallowed exception.

**cbor2 6.1.4 (task 4).** Verified: canonical venv is cbor2 6.1.4 / pycose 1.1.0; **all 32**
decodes raise `TypeError: Bytes cannot be decoded as COSE message` (the tag value is a `tuple` and
the nested map is a `frozendict`, so `isinstance(cose_obj, list)` and `type(phdr) is not dict`
both fail). This is not a duplicate-handling result.

The report says the finding "would need re-measurement, not extrapolation" — I did that
measurement, and it strengthens the result. Under cbor2 6.1.4 with `cbor2.loads` wrapped to convert
only `tuple`→`list` and `frozendict`→`dict` (neutralising the container incompatibility and nothing
else), pycose 1.1.0 behaves identically to the 5.6.5 run: D1/D2/D7/M7 decode, collapse to one
header entry, and verify `True`; B1 fails; C5 fails; B3 succeeds. **The duplicate acceptance is not
an artefact of cbor2 5.6.5's duplicate semantics** — both versions collapse repeated keys
last-wins. Also worth recording: cbor2 6.1.4 exposes `allow_duplicate_keys=False`
(`CBORDecodeError: Duplicate map key: 1`), a conformant path pycose does not use; cbor2 5.6.5 has
no such option at all. Probe: `cbor2_confounder.py`, log `cbor2_confounder.log`.

---

## 5. go-cose v1.3.0 (task 3) — PASS

Rebuilt the mission driver in scratch from its own source and ran it over the corpus; then wrote a
separate minimal Go probe against go-cose v1.3.0 and ran that too. Both agree cell for cell with
`matrix.tsv`:

- **13/13 duplicate-bearing fixtures are rejected at `UnmarshalCBOR`**, each with an explicit
  duplicate-key error naming the label and the map index: key `"1"` for D1, D2, D3, D5, B1, B2,
  M4, M5, M7 and key `"4"` for D4 and M6 (all `invalid protected header`), key `"1"` for D6 and
  key `"4"` for D7 (both `invalid unprotected header`);
- controls C1–C3 decode and verify; A1 accepts; A2 fails with
  `algorithm mismatch: verifier EdDSA: header ES256`; A3 fails `algorithm not found`;
- C4/C5/X4/B3 fail with `algorithm not found` because `ensureVerificationAlgorithm`
  (`headers.go:428`) consults only `Protected`, which masks those cells — the report says this;
- `DupMapKey: cbor.DupMapKeyEnforcedAPF` is confirmed at `cbor.go:41`;
- `MarshalProtected` returns `RawProtected` when non-empty (`headers.go:365`), and the reported
  `Sig_structure` equals the wire-derived basis in every decoded cell (I checked all of them).

"Neither is rebindable" holds in the tested direction: pycose's B1/B2 fail verification, go-cose
never decodes them. The one qualifier is B3, where pycose verifies bytes other than the transmitted
protected bstr — see §7.1 for why that is probably correct behaviour, not rebinding.

---

## 6. False positives / negatives (task 5)

Searched specifically for the four failure modes named in the brief.

- **A fixture rejected for malformed CBOR rather than the duplicate:** none is miscounted. M1
  (protected not a map) and M2 (truncated) carry no duplicate and are excluded from the §9 set;
  M4/M5/M6 are duplicate-bearing but their rejections are correctly credited to the invalid value
  via the twins.
- **A signature that is not actually valid:** none. All 32 fixtures verify under an independent
  Ed25519 implementation over the declared basis; every accept cell is a real signature acceptance.
- **A test that cannot fail:** I found no load-bearing unfalsifiable assertion. The suite's
  weak point is environmental, not logical: in the canonical venv the two pycose tests *skip*
  (cbor2 6.x) and the go test skips without a driver, so the canonical "7 passed" asserts only
  corpus structure and generator determinism. That is disclosed in the report.
- **A false positive in the verdict:** one, normative rather than empirical — §7.1.

Additional observations that weaken defensibility but not the result:

- the `tbs_equals_raw_basis` column reads `False` for decode-rejected cells (`"" != basis`), which
  means "no `Sig_structure` observed", not "different bytes". The report does not misuse it, but a
  downstream reader of `matrix.tsv` could.
- D5/B2's duplicate is value-level only (equal decoded key, different key bytes), so a
  byte-comparing duplicate detector would miss it. go-cose doesn't, pycose can't; the report
  describes the fixtures correctly but does not say that they don't isolate the duplicate axis.

---

## 7. Where the report overstates

### 7.1 The `a0`/`b''` claim is not established (substantive)

Report §8.5: *"pycose accepts a message whose transmitted protected bytes are not the bytes that
were signed, and rejects the one whose bytes are. RFC 9052 §3 requires recipients to accept both
encodings of the empty protected map … a §3 acceptance deviation."* §11.3 and §14.3 repeat it.

The primary text says the opposite:

- §3, immediately after the sentence the report quotes: *"The zero-length byte string encoding is
  preferred, because it is both shorter and **the version used in the serialization structures for
  cryptographic computation**."*
- §4.4, field 2, immediately after the sentence the report quotes: *"If there are no protected
  attributes, **a zero-length byte string is used**."*

Under both sentences, a sender with an empty protected map must put `h''` in `Sig_structure`
whether the body transmits `h''` or `a0`; a recipient verifying such a message computes over `h''`.
That is exactly pycose's `_base_structure` behaviour (`len(self.phdr) == 0 → b''`). On this
reading:

- **C5** (transmits `a0`, signs over `a0`) is a *non-conformant sender*; pycose's
  `SIGNATURE_REJECTED` is correct, not a deviation.
- **B3** (transmits `a0`, signs over `h''`) is the conformant encoding of an `a0` message; pycose's
  `ACCEPT` is correct, not a rebinding.
- **go-cose's** preservation of `a0` in `Sig_structure` (which the report presents as the good
  behaviour) is, on this reading, the questionable one.

The opposite reading (the received bstr is always the signed content) is defensible only by
ignoring the two sentences above. I would call the point **at best unresolved and most likely
resolved in pycose's favour**; it is certainly not a §3 violation on the strength of the text
quoted in the report. Required fix: either withdraw §8.5's normative characterisation and §14.3, or
re-frame it as an open ambiguity with both §3/§4.4 sentences quoted and no "deviation" label. A
real end-to-end adjudication would need a third stack, because go-cose masks every `a0`/unprotected-
`alg` cell behind `algorithm not found`.

This does not touch the duplicate-label result: B3 and C5 are outside the 13.

### 7.2 "No application-level check is possible" is too strong

Limitation 4 says pycose "offers no hook … so no application-level check is possible with this
stack." Measured: for D1, `msg.phdr_encoded == a201270127` — the duplicated protected map is
handed to the caller verbatim, and a defensive application can re-parse it and reject. For D6/D7
the unprotected map is exposed only as a collapsed dict (`uhdr_encoded` returns `self._uhdr`; no raw
unprotected bytes are retained), so those two are invisible through the API — but the caller still
holds the message bytes it passed to `decode`. The defensible claim is: **pycose implements neither
enforcement mechanism §9 names, and nothing in its API tells an application that a duplicate may be
present**; an application can only comply by independently re-parsing the input. That is still a
serious finding, but it is a different sentence from the one in the report, and the report's
strongest formulation is the one most exposed to a library author's rebuttal.

### 7.3 §9 vs §3 (framing)

§9 opens with *"The restriction applies to the encoding of the Sig_structure, the Enc_structure,
and the MAC_structure."* Whether the duplicate sentence is confined by that bullet is arguable
(the report concedes this in §11.5). §3 has no such scope problem: *"Labels in each of the maps
MUST be unique. When processing messages, if a label appears multiple times, the message MUST be
rejected as malformed."* The status line "RFC 9052 §9 nonconformance" should become "§3/§9
duplicate-label nonconformance", with §3 as the primary citation. For D6/D7 (unprotected map
duplicates) §9's `Sig_structure` emphasis is weakest and §3 carries them alone; the current
`spec_rule` label `rfc9052-s9-single-map-duplicate` should be split or annotated.

### 7.4 Minor

- D5/B2 also violate §9's minimum-length rule, independently of duplicates; the report doesn't say
  so, and it is a second, cleaner §9 hook for those two cells.
- Report §8.4 groups D4 under the `found duplicate map key "1"` errors; D4 is the duplicate-`kid`
  fixture and its error names key `"4"` (index 2). Cosmetic, but it is a factual slip in a
  paragraph that otherwise quotes errors exactly.
- The driver binary size in the report (5 351 424 B) differs from my rebuild (5 350 912 B); the
  behaviour is identical, so this is a bookkeeping difference, not a discrepancy in results.
- `10/13 parsed and processed` vs `7/13 verify True` (§4 above) should be stated separately in any
  summary that leaves the report.

---

## 8. Confirm / refute against the task's list

| Claim | Status |
|---|---|
| pycose 1.1.0 parses/processes 10/13 duplicate-bearing fixtures | **Confirmed** (D1–D7, B1, B2, M7) |
| … and `verify_signature()` returns `True` | **Confirmed for 7 of the 10** (D1, D2, D4, D5, D6, D7, M7); D3 raises, B1/B2 return `False` |
| go-cose v1.3.0 rejects 13/13 | **Confirmed** (13/13 `DECODE_REJECT`, each with a duplicate-key error) |
| Neither is rebindable | **Confirmed for the tested direction**; pycose's B3 byte substitution is an empty-map normalisation question, not rebinding (§7.1) |
| pycose's empty protected map `a0`/`b''` case is a separate §3 issue | **Separate: yes. A §3 issue: not established, probably refuted** (§7.1) |
| tstr `"alg"` alias is divergence, not §9 | **Confirmed** — `label = int / tstr` makes them different labels; A1–A3 carry no duplicate; pycose aliases through `fullname.upper()` and A2 verifies with EdDSA despite `1 = ES256` |
| RFC 9052 §9/§3 quotations and SHA-256 | **Confirmed verbatim**, hash matches |

---

## 9. Required revisions before this can pass

1. **§8.5 / §11.3 / §14.3:** withdraw the `a0` "§3 acceptance deviation" characterisation or
   re-frame it as unresolved, quoting §3's "version used in the serialization structures" and
   §4.4's "If there are no protected attributes, a zero-length byte string is used". Do not create
   the separate `a0` finding as recommended in §14.3 until a stack that can verify an `a0` message
   end-to-end is tested.
2. **Limitation 4:** replace "no application-level check is possible" with the measured statement
   (`phdr_encoded` exposes the raw protected map; the unprotected map is exposed only collapsed;
   pycose implements neither §9 mechanism).
3. **Status line / §8.4:** cite §3 as the primary rule and §9 as supporting; annotate D6/D7 as
   §3-only if the `spec_rule` string is kept.
4. **§8.4:** state the 7/13 `True` count separately from the 10/13 processed count.
5. **§8.2:** note that D5/B2 are compound (value-duplicate + non-minimal encoding) and that the
   functional control for M7 is M4t.

None of these changes the empirical matrix, the corpus, or the core conclusion.

---

## 10. Is pycose's §9 nonconformance established, and what remains

**Established for the configuration actually run** — pycose 1.1.0 with cbor2 5.6.x — that a
duplicate-label `COSE_Sign1` is decoded, collapsed to its last value, verified, and returned; the
library neither fails the parse nor exposes the duplicate set, and repeated labels in the
*unprotected* map are not recoverable from its API at all. That is neither of the two enforcement
mechanisms §9 names and it contradicts §3's MUST-reject. It is **not** established that every
pycose deployment is in this state: under cbor2 6.1.4, as installed today, pycose decodes nothing
at all. The finding is a property of the version pair and should be recorded as such.

**What remains for a second implementation:**

1. A third stack — `coset` (Python), cose-rust, cose-c or cose-java — to determine whether silent
   last-wins is pycose-specific or ecosystem-wide. The corpus and the JSON I/O shape make a driver
   mechanical.
2. A pycose that runs on cbor2 6.x (or that plumbs `allow_duplicate_keys=False`) — the conformant
   path exists in cbor2 6.1.4 today and pycose does not use it.
3. An `a0` adjudication with an implementation that can verify an `a0`-encoded message end-to-end;
   go-cose's `algorithm not found` policy makes it unusable as the reference for that cell.
4. Independent reproduction by a second reviewer before any `vrf-` promotion; the report's own
   §14.4 (do not promote) is correct.

---

## 11. Reviewer artefacts

All under `C:\Users\Dhane\frontier-execution\2026-11-25\evidence\cose-review\`:
`independent_fixture_audit.py` / `audit.log`, `pycose_recheck.py` / `.json` / `.log`,
`gocose_recheck.py` / `.json` / `.log`, `go-driver-review/main.go` + `go_review.log` (my own probe),
`tbs_check.py` / `.log`, `cbor2_confounder.py` / `.log`, `quote_check.py` / `.log`,
`pytest_isolated.log`, `pytest_canonical.log`.

Reproduction: run the scripts with the mission venv
(`...\envs\cose\Scripts\python.exe -B <script>`), except `cbor2_confounder.py`, which needs the
canonical venv (cbor2 6.1.4); `quote_check.py` runs under either. The two Go binaries built for
this review were deleted after the final run (10.7 MB→0.10 MB): rebuild them with `go build` in
`go-driver-mission/` and `go-driver-review/` — both use the module cache already present at
`C:\Users\Dhane\go\pkg\mod`, so no network is needed.
