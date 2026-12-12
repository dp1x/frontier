# X509 — Independent review of `reports/x509.md`

**Reviewer:** independent non-synthesizer reviewer (adversarial mandate)
**Operation:** `frontier-exec-2026-11-25`
**Worktree reviewed:** `C:\Users\Dhane\frontier-execution\2026-11-25\wt\x509` (branch `exec/2026-11-25-x509`, base `f961b7d`)
**Report:** `C:\Users\Dhane\frontier-execution\2026-11-25\reports\x509.md`
**Evidence:** `C:\Users\Dhane\frontier-execution\2026-11-25\evidence\x509\`
**Verdict:** **REVISE**

The core measurements reproduce. The anchor observation is genuine on four cores, the `{absent,1,0}` control executes and passes, the self-issued counting split is 13/13 H1 for certvalidator/OpenSSL and 13/13 H3 for pyca/Go, the `C2_si_pl0` pyca `signature` class is a masked path-length rejection (I witnessed this directly, not just by inference), the `T4`/`T5` results are correct, and the cyclic-shift filename correction is right. The report does **not** claim a violation without warrant; it explicitly classifies the result as a conformance observation and keeps the finding at `candidate`.

The report nevertheless needs revision before it can support promotion. One of its six claimed corrections is wrong (the certvalidator presentation-order finding is an artifact of the low-level `validate_path` API, not a property of certvalidator), the RFC line-number citations are false locators, one OpenSSL quote in §8.2 is from a different case, and several sentences overstate what the evidence supports.

---

## 1. What I re-ran (read-only)

All runs were from a copy of `crypto/x509-pathlen/` under `R:\Temp\x509rev`; the worktree was not edited, and `git status` after the review is unchanged from the worker's state. Python was `C:\Users\Dhane\frontier\.venv\Scripts\python.exe -B` (`PYTHONDONTWRITEBYTECODE=1`).

| run | result |
|---|---|
| `minimal_matrix.py --out <temp>` | 8 rows; committed evidence copy regenerated **byte-identically** (3358 bytes, SHA-256 `DB879DEC9D8B39FAB073974DF95CC0501ABB975770010A17159F4D067CD1C42F`) |
| `adjudication_matrix.py --out <temp>` | 95 rows; all `ANCHOR`, `MIN`, `T` verdicts and reason classes match the committed evidence; model fit 13/13 H1 for certvalidator + OpenSSL (default and strict), 13/13 H3 for pyca + Go |
| `gen_corpus.py`, `adapter_webpki.py`, `adapter_certvalidator.py`, `adapter_external.py` | 20-case corpus regenerated; pyca 16/20, certvalidator 19/20, OpenSSL default/strict 19/20, Go 18/20; per-cell classes match §8.1 |
| four X.509 pytest files | 39 tests pass, exit 0 |
| `frontier.cli validate` | `ok: research state structurally consistent` |
| `ruff check` on the new Python files | `All checks passed!` |
| RFC 5280 hash/line check | 352580 bytes, SHA-256 `A2F2628C…345D`, as recorded |
| manifest hash check | 15 of 45 entries mismatch; every `certs/*.der` hash is correct |
| wheel SBOM | 39 components; `cryptography-x509-verification`, `cryptography-x509`, `openssl`; **no rustls-webpki** |
| extra adversarial check (below) | AKI-perturbation makes pyca report `path length constraint violated` on `C2_si_pl0`, `A2_si_pl0`, `B2_si_pl1`, `c11`, `c13` |
| extra adversarial check (below) | certvalidator's high-level `CertificateValidator` is order-independent on forward/reversed intermediates and matches H1 |

---

## 2. Task 1 — RFC 5280 §6.1/§6.2 and the anchor sweep

### 2.1 The quotations are verbatim; the line numbers are not file lines

Every quoted fragment is present in the hash-verified RFC text. The quoted sections are correct: the self-issued definition and the "not counted" sentence are in §6.1; the step-(3) sentence is in §6.1; 6.1.1(k), 6.1.4(l), 6.1.4(m), 6.2, and 4.2.1.9 are correctly attributed.

The line numbers in §3 are **`str.splitlines()` indices, not newline-delimited file lines**. The RFC contains 151 form-feed (`\x0c`) page breaks; `splitlines()` returns 8610 entries while the file has 8459 `\n` characters. `evidence/x509/_extract.py` uses `text.splitlines()`, and the report copied those indices as "file lines". The actual LF line numbers are:

| quotation | report line | actual file line | delta |
|---|---:|---:|---:|
| §6.1 self-issued definition / not counted | 4173 | **4100** | −73 |
| §6.1 step (3) excludes final cert | 4186 | **4113** | −73 |
| §6.1.1 (k) max_path_length init | 4510 | **4431** | −79 |
| §6.1.4 (l) decrement | 4922 | **4836** | −86 |
| §6.1.4 (m) clamp | 4926 | **4840** | −86 |
| §6.2 MAY augment | 5084 | **4995** | −89 |
| §6.2 anchor extensions free to process | 5107 | **5018** | −89 |

This matters because the report's own standard is that a locator resolving to nothing is the same defect as a fabricated citation (`minimal_oracle.py` docstring; `rev-2026-0022` refutation 4). The quotes survive; the locators do not. `tests/test_x509_pathlen_citations.py` checks only that fragments are present, so it does not catch this.

The normalised offsets are mostly usable: 4.2.1.9 at 87637 and 88067 match a standard `re.sub(r"\s+", " ", text)` normalisation exactly. The 165010 / 161623 / 9830 offsets point at quoted sub-phrases rather than the first word of the quotation (for example 165010 is the start of "is not included…", 106 characters into the sentence that begins "When the trust anchor…"), so they are locators inside the quote, not false content locators. The line numbers are the concrete error.

### 2.2 Is anchor extension processing a conformance requirement or implementation policy?

It is **implementation policy, not a §6.1 requirement**. §6.1 says a self-signed trust anchor "is not included as part of the prospective certification path"; §6.2 says implementations using self-signed certificates to specify trust anchor information "are free to process or ignore such information" and may "modify the algorithm to apply a path length constraint to a specific trust anchor during the initialization phase", with §6.1 as "the minimum conditions". The report's conclusion on this point is correct.

There is a real textual counterweight, and the report's §8.5 overstates it away: §6's preamble says "Implementations are REQUIRED to derive the same results but are not required to use the specified procedures." §6.2's MAY-augment is scoped to paths "that begin with a particular trust anchor", while the H3 counting rule is global. The report's §12 item 1 admits this and preserves the G11 role's contrary reading, but §8.5 says an over-strict core is "inside the permitted envelope" and that calling it a violation "would require a source that says the equivalence obligation is not defeasible by 6.2; none was found." The §6 preamble is exactly such a source on a literal reading. The safe statement is: the measurements establish a conformance observation, not a violation; the permissive reading is one defensible reading, contested by the preamble; the finding stays `candidate`. The report's "Defect? Not established" is right; the sentence that follows should be softened.

### 2.3 The six-cell anchor sweep

Re-ran all six cells. The result is exactly the report's §8.2 table:

| case | pyca | certvalidator | OpenSSL default | OpenSSL strict | Go |
|---|---|---|---|---|---|
| `S_absent_1int` | ACCEPT | ACCEPT | ACCEPT | ACCEPT | ACCEPT |
| `S_absent_2int` | ACCEPT | ACCEPT | ACCEPT | ACCEPT | ACCEPT |
| `S_pl1_1int` | ACCEPT | ACCEPT | ACCEPT | ACCEPT | ACCEPT |
| `S_pl1_2int` | REJECT(path_len) | REJECT(path_len) | REJECT(path_len) | REJECT(path_len) | REJECT(path_len) |
| `S_pl0_1int` | REJECT(path_len) | REJECT(path_len) | REJECT(path_len) | REJECT(path_len) | REJECT(path_len) |
| `S_pl0_2int` | REJECT(path_len) | REJECT(path_len) | REJECT(path_len) | REJECT(path_len) | REJECT(path_len) |

The `absent` control accepts on every configuration. The ICA/EE DER is byte-identical across the three anchor variants at each depth (`intermediates.pem` SHA-256 `5FA6E355…A59CF`, `leaf.pem` `853B5AD1…AAD5DC` for 1int; `0AEF2C98…970BB`, `1A65F1E1…70F4` for 2int). The only path-validation-relevant variable is the anchor's `pathLenConstraint`. The claim that 4/4 cores enforce the anchor's constraint, with an absent control, is **confirmed**.

Two phrasing corrections:

- The three anchors do **not** differ only in `pathLenConstraint`. The serials are `absent=1000`, `pl1=1001`, `pl0=1000`, and the TBS/signature differ. The serial is not path-validation-relevant, but "differ only" / "the only variable at DER level" is literally false. Say "the only path-validation-relevant variable".
- The quoted OpenSSL rejection in §8.2, `CN=Frontier Root pl0 error 25 at 2 depth lookup`, is from the 20-case corpus case `c17_anchor_constrained`, not from the anchor sweep. The sweep's own errors are `CN=Sweep Root error 25 at 2 depth lookup` (`S_pl0_1int`) and `... at 3 depth lookup` (`S_pl0_2int`). The conclusion is supported; the quote is misattributed.

### 2.4 "Does each core treat the anchor as certificate 1?"

**Behaviorally, yes in arithmetic; mechanistically, no single treatment is established.** The six cells show that the anchor's constraint bounds the number of non-self-issued intermediates below it: `pl1` admits one, not two; `pl0` admits none; `absent` is unlimited. That is the certificate-1 arithmetic. But the six cells cannot distinguish "anchor is certificate 1 with n including the anchor" from "the anchor's constraint is applied as a pre-path initialisation clamp"; both produce these verdicts. The source mechanisms differ:

- certvalidator seeds `max_path_length` from `trust_anchor.max_path_length` at `validate.py:286-289` ("Step 1 k") and walks the non-anchor path from index 1 — the RFC 6.2 initialization example, not a path membership.
- pyca checks the anchor's `BasicConstraints` as an issuer at `current_depth=1` (`policy/mod.rs:467-474`; `lib.rs:488-517`), which is certificate-1-equivalent depth arithmetic.
- Go checks `len(currentChain)-1` against `c.MaxPathLen` (`verify.go:508-511`), also certificate-1-equivalent.
- OpenSSL's source was not inspected; only its verdicts and error codes are measured.

The report's §8.2 "the rejection pattern is exactly the pattern produced by treating the anchor as certificate 1" is acceptable as a **pattern** description, but "each core treats the anchor as certificate 1" would overstate a common mechanism. The report's §3 already documents the different mechanisms; §8.2 should say "the constraint arithmetic is certificate-1-equivalent", not assert a shared internal treatment.

---

## 3. Task 2 — Reproduction of the committed matrix and anchor cells

**Minimal matrix:** confirmed byte-identical, not merely JSON-equal. The regenerated committed copy in the temp copy is 3358 bytes with the same SHA-256 as the tracked `crypto/x509-pathlen/minimal_matrix_committed.json`. All 8 rows match: `C2_si_pl0` is the only H1/H2 discriminator; pyca rejects `A2_si_pl0` and `B2_si_pl1` with `signature`; certvalidator agrees 8/8. The report's "after the newline fix, byte-identical" is accurate; the uncommitted `newline="\n"` fix is what makes it stable on Windows.

**Anchor sweep:** confirmed all six cells and the absent control, as above. The report's "4/4 cores enforcing anchor pathLen" is confirmed at the verdict/reason-class level.

**Twenty-case corpus:** regenerated and re-run; the agreement counts and reason classes in §8.1 are confirmed (pyca 16/20 with `c04`, `c11`, `c15`, `c17`; certvalidator 19/20 with `c17`; OpenSSL default 19/20 with `c17`; OpenSSL strict 19/20 with a `c19` reason-class change from `path_len` to `other`; Go 18/20 with `c11`, `c17`). The `c18`/`c19` classes are as recorded (`c18`: pyca `path_len`, certvalidator/OpenSSL `other`, Go `signature`; `c19` strict: `other`).

**T family:** confirmed T1 ACCEPT, T2 REJECT(path_len), T3 pyca `signature` / certvalidator+OpenSSL ACCEPT / Go `path_len`, T4 all REJECT, T5 all ACCEPT. The committed `raw/go_output.txt` (ServerAuth configuration) and the new `go_verify.go` (ExtKeyUsageAny) agree on all five verdicts, so the configuration difference does not change the T-family result.

**Model fit:** confirmed 13/13 H1 for certvalidator and OpenSSL default/strict; 13/13 H3 for pyca and Go; the "cells that differ from H1" lists are exactly `A2_si_pl0`, `B2_si_pl1`, `T3` with the recorded classes. The report's table is accurate.

---

## 4. Task 3 — Self-issued split, `C2_si_pl0`, `T3`/`T4`/`T5`, cyclic shift

### 4.1 The 13/13 split

Confirmed. `certvalidator` and both OpenSSL configurations match H1 on all 13 MIN+T cells; pyca and Go match H3 on all 13. The report's "2–2" split is a **model fit**, not 2 cores with admissible `path_len` evidence on each side: pyca's three divergent cells are `signature`-class and inadmissible as recorded. The report says this in §7 but §8.5's "13 admissible comparison cells" and the recommended disposition's unqualified "2–2" should be labelled "13 model-fit cells; pyca's H3 side is inferred from its rejection set and source, not from admissible `path_len` cells on the recorded corpus."

### 4.2 `C2_si_pl0` pyca `signature` is a masked path-length rejection — directly witnessed

The report's inference is correct, and I confirmed it with a controlled perturbation rather than only reading the source:

- Baseline `C2_si_pl0`: pyca `REJECT`, detail `validation failed: candidates exhausted: signature does not match`.
- Rebuild `C_d_si` (the child of the self-issued `C_si`) with the same subject, issuer, public key, serial, validity and extensions, but replace its `AuthorityKeyIdentifier.keyIdentifier` with a random 20-byte value; re-sign with `C_si`'s private key. The rebuilt certificate's signature verifies with the true issuer (`C_si`), and the chain remains valid; only the candidate-ordering hint changes.
- With that perturbation pyca returns `REJECT(path_len)`, detail `validation failed: candidates exhausted: path length constraint violated`.
- The same perturbation on `A2_si_pl0` (the leaf's AKI), `B2_si_pl1` (`B_d_si`'s AKI), `c11_pair1_selfissued` (`icd0_under_si1`'s AKI) and `c13_pair2_selfissued` (`icd0_under_si0`'s AKI) changes pyca's class from `signature` to `path_len` in every case, with the rebuilt certificate's signature verifying against the true issuer.

Mechanism: pyca orders candidate issuers by AKI/SKI likeliness (`lib.rs:402-418`); with the hint removed/mismatched, the same-DN wrong candidate is tried first (signature failure) and the correct candidate last (path-length failure), and `CandidatesExhausted(last_err)` reports the last error (`lib.rs:551-566`). This is exactly the report's mechanism. It is not just an interpretation: the masked path-length rejection can be made visible by a one-extension perturbation. The report's limitation 4 ("the exact per-cell error precedence was not separately witnessed") and unresolved item 5 are therefore too pessimistic; the claim can be upgraded from "interpretation" to "demonstrated masking". The recorded cells remain inadmissible as recorded, as the report correctly says.

For `C2_si_pl0` specifically, the underlying path-length rejection is expected under both H1 and H3 (C_si's own `pathLenConstraint=0` forbids the real intermediate `C_d_si`), so the masking does not by itself discriminate H1 from H3. The report's §8.3 treats C2 as the H1/H2 discriminator, not an H1/H3 discriminator; that is correct. The report's §7 sentence "the correct-parent chain fails at the path-length check (because depth is incremented unconditionally)" overgeneralises: for C2 the failure at C_si is H1-expected. The H3-specific masking is on `A2`, `B2`, `T3` (and `c11`); the report should distinguish these.

### 4.3 `T3`/`T4`/`T5`

The verdicts reproduce exactly: T3 pyca `signature`, certvalidator/OpenSSL ACCEPT, Go `path_len`; T4 all REJECT; T5 all ACCEPT. `T4`/`T5` are the **matched** pair: both are `R -> C(pl2) -> S(SI, pl0/pl1) -> I_S -> EE`, identical shape, with only S's `pathLenConstraint` changing (0 vs 1). They also show the pyca signature-vs-accept behavior (T4 `signature`, T5 ACCEPT). The report's §7 uses `T3` vs `T5` as "the behavioural evidence" and says "both contain the same DN collision"; that is weaker: T3 is a 3-certificate chain with the collision at the leaf, T5 is a 4-certificate chain with the collision at the intermediate `I_S`. `T4`/`T5` is the clean matched comparison and should replace or supplement T3/T5 in that argument. The T3/T5 conclusion is not false, but the pair is not a single-variable comparison.

### 4.4 Cyclic-shift filename correction

Confirmed. `raw/openssl_T1.txt` names `EE_T1` and its chain is `CA-A -> Root`; `openssl_T2.txt` names `EE_T2`; `openssl_T3.txt` names `EE_T3`; `openssl_T4.txt` names `EE_T4`; `openssl_T5.txt` names `EE_T5`. Each `raw/untrusted_T*.pem` also contains the certificates for its own T case. The README's "cyclically shifted" mapping (`T1 -> T5`, `T2 -> T1`, `T3 -> T3`, `T4 -> T4`, `T5 -> T2`) is false. The report's correction is right.

Separately, the README still attributes the self-issued rule to "RFC 5280 6.1.1"; the paragraph is in §6.1, not §6.1.1. The report's §14 correction list does not include this, although `fnd-2026-0016` already records the same section correction. It should be added.

---

## 5. Task 4 — `fnd-2026-0016`, `vrf-2026-0018`, `msn-2026-0022`, `rev-2026-0021`

The report's reconciliation of the graph is substantially correct:

- `fnd-2026-0016` is `status: candidate`, `epistemic_status: interpretation`, `classification: conformance-observation`, with the two execution blockers (control sweep not executed; `c11` `signature` class unexplained) and further blockers (deliberateness; errata/ITU-T not consulted).
- `vrf-2026-0018` says `verdict: VERIFIED`, `epistemic_status: verified_conclusion`, and `promotion_decision: "Promote fnd-2026-0016 to verified_conclusion…"`; the finding was never promoted.
- `msn-2026-0022` is `status: verified` and its `terminal_reason` says "Finding fnd-2026-0016 promoted to verified_conclusion" — false as a record of the finding.
- `rev-2026-0021` says `do_not_promote_reclassify`; its two refutations (the anchor behaviour is not a `spec-violation`; the core is not rustls-webpki) are confirmed, and its two stated execution gaps are now addressed (control sweep executed; `signature` class explained and, as shown above, directly witnessed).

The report's recommendation — keep `fnd-2026-0016` at `candidate`, do not promote from the execution worktree, commission an independent review, and split the finding into (a) anchor constraint binds, (b) self-issued counting split, (c) pyca masking explanation, (d) `c11`/`T3` inadmissible as recorded — is sound. The core anchor claim is reproduced and extended to four cores; the report's recommendation to promote only after this review and the promotion pipeline is correct.

Nuances the report should correct:

1. **The `vrf` correction should be scoped.** `promotion_decision` is unambiguously wrong. Changing `epistemic_status` is a judgment call: that field can describe the verification's own status, not the finding's. Correct `promotion_decision`; clarify the `epistemic_status` scope rather than mechanically rewriting it.
2. **The `msn` status is not addressed.** The report corrects the `terminal_reason` but not `status: verified`; the mission can be `verified` as a mission while the finding stays `candidate`, but the report should say so explicitly, or the mission should be reclassified if its acceptance criteria required promotion.
3. **"Both blockers discharged" is only the two execution blockers.** The fnd's `blockers_remaining` also includes "whether the trust-anchor convention is deliberate remains open for the ecosystem"; the errata/ITU-T check remains a limit in its `limits_of_this_review`. The report's §12 notes these, but §14's table could read as all blockers cleared.
4. **The fnd's `promotion_blockers` still name rustls-webpki** ("Source-level confirmation inside rustls-webpki is missing…"). The report corrects the adapter label but not this stale field; it should be corrected with provenance before promotion.
5. **"Neither was performed here" is wrong for validation.** `frontier.cli validate` was run and passed (§10). What was not performed is `frontier.promotion` and the independent review in the execution worktree. Say "the promotion step and the independent review were not performed in the worktree; structural validation passed."
6. **The fnd qualifier's pyca side is inferred.** The report says the withdrawn self-issued claim's phenomenon is "real on `A2_si_pl0`, `B2_si_pl1`, `c11` and `T3`, where pyca and Go count a self-issued certificate". Go's cells are admissible `path_len`; pyca's are `signature`-class and inadmissible as recorded. My AKI perturbation confirms pyca's counting, but the fnd claim should distinguish "Go: measured `path_len`" from "pyca: inferred from the H3 model fit and the masked rejection, now directly witnessed by perturbation". Otherwise the "2–2" split reads as four admissible cores when only three admissible cells carry the H3 side.
7. **"rev-2026-0021's two stated gaps are closed by execution"** is accurate for the control sweep and the `c11` explanation; the `c11` closure is source-level plus perturbation, not a `path_len` message on the recorded cell. The report's §11 item 4 says the exact precedence was not witnessed; my perturbation closes that, but the report's own text should be internally consistent.

---

## 6. Task 5 — Corrections, and where the report overstates

### 6.1 Corrections that are confirmed

- **`c18`/`c19` are confounded controls.** `corpus.py:153-159` gives both chains a `pathlen=0` CA (`ica0_nokcs`, `ica0_noncrit`) followed by a CA (`icb_under_nokcs`, `icb_under_noncrit`) then an EE. The oracle rejects both with "6.1.4 (l): max_path_length is 0 … at non-self-issued certificate 2", i.e. they already violate pathLenConstraint. The reason classes differ across cores exactly as the report says (`c18`: pyca `path_len`, certvalidator/OpenSSL `other`, Go `signature`; `c19` strict: `other`). The docstring claim that these controls isolate keyCertSign / BC-criticality is not supported. Confirmed.
- **15 stale manifest hashes.** `selfissued/manifest.json` has 45 entries; 15 mismatch: `gen.py`, `raw/go_command.txt`, `raw/go_output.txt`, `raw/go_version.txt`, `raw/openssl_T1..T5.txt`, `raw/openssl_version.txt`, `raw/untrusted_T1..T5.pem`. Every `certs/*.der` hash is correct. The report's count and "DER hashes are correct" statement are confirmed.
- **Adapter label is rustls-webpki vs pyca.** `adapter_webpki.py:18` says the core is rustls-webpki; the wheel SBOM has 39 components including `cryptography-x509-verification` and no rustls-webpki. The docstring also claims "a GENERIC path verifier, not a server-auth policy" while the code calls `build_server_verifier(DNSName("example.invalid"))`; the observed `c04`/`c15` `key_usage` rejections are the consequence. Confirmed.

### 6.2 The presentation-order correction is refuted

This is the report's most serious secondary error. The report says:

- §7: "certvalidator changed on all 7 … Its path builder is presentation-order dependent (LIFO, no backtracking)."
- §8.5: configuration effect (iii) "certvalidator's verdicts depend on intermediate presentation order".
- §11.5: "certvalidator's H1 fit is presentation-order dependent … a caller that supplies intermediates in another order gets a different answer."
- §14 correction (v): "certvalidator's self-issued results are presentation-order dependent".

The probe's certvalidator path is built by `run_certvalidator` as `ValidationPath(anchor)` followed by `path.append(cert)` for the supplied chain. The low-level `certvalidator.validate_path` **walks the given path in order** (`validate.py:299-301`) and checks each certificate's signature against the previous certificate's public key. Reversing the intermediates produces `[anchor, reversed intermediates, target]`, which is not a valid certification path: the first non-anchor certificate is not issued by the anchor, and the signature check fails. The change from ACCEPT to `signature` is the expected rejection of an invalid path, not evidence of a "path builder" order dependence. The driver never invokes certvalidator's path builder; it uses the low-level `validate_path` with a caller-constructed path, and the caller's order is the path order.

I tested certvalidator's actual path builder, `CertificateValidator` (the high-level class that builds paths from an unordered `intermediate_certs` list via `registry.py:325-353`):

| case | forward | reversed |
|---|---|---|
| `A2_si_pl0` | ACCEPT | ACCEPT |
| `B2_si_pl1` | ACCEPT | ACCEPT |
| `C2_si_pl0` | REJECT(path_len) | REJECT(path_len) |
| `T1` | ACCEPT | ACCEPT |
| `T2` | REJECT(path_len) | REJECT(path_len) |
| `T3` | ACCEPT | ACCEPT |
| `T4` | REJECT(path_len) | REJECT(path_len) |
| `T5` | ACCEPT | ACCEPT |

The high-level class is order-independent and matches H1. The report's "certvalidator's path builder is presentation-order dependent (LIFO, no backtracking)" is therefore false: the registry's `_walk_issuers` is recursive branching, not LIFO; the order dependence is in the low-level `validate_path`'s precondition that the caller supply an ordered path, and the probe's reversed list violates it. The report's own probe design says a control that changes verdict makes the probe uninterpretable; it acknowledges "one did" but then interprets the control change as a certvalidator finding. The correct conclusion is: the probe is uninterpretable for certvalidator; the pyca/OpenSSL/Go controls pass; the pyca result (unchanged on all 7) is valid because pyca's `verify` takes an unordered intermediate list. The certvalidator H1 fit is **not** order-dependent; it is robust under the high-level path builder. Correction (v) should be withdrawn, §8.5 effect (iii) removed, and §11.5 rewritten.

Two related documentation errors: `minimal_matrix.py`'s comment says "ValidationPath(anchor) PREPENDS the anchor, so the anchor ends up at the END of the list"; `ValidationPath.__init__` calls `prepend`, which inserts at index 0, so the anchor is at the beginning. The code is correct; the comment is wrong. The report did not correct it.

### 6.3 Additional overstatements and inaccuracies

1. **§8.5 "all verdict-neutral except the policy one."** The three effects are not all verdict-neutral except one: (i) pyca's server policy changes `c04`/`c15` from ACCEPT to REJECT; (ii) `-x509_strict` changes only `c19`'s reason class; (iii) the probe's certvalidator change is verdict-changing, but it is an invalid-path artifact (see 6.2). The sentence should be replaced with a precise list: one policy-layer verdict change, one reason-class-only strict-mode change, and no valid-path presentation-order effect for certvalidator.
2. **§8.5 "the only difference that survives across the 13 admissible comparison cells."** The 13 MIN+T cells include pyca's three `signature`-class cells, which the report itself calls inadmissible as recorded. Say "13 model-fit cells; three pyca cells are signature-class and inadmissible as path-length evidence."
3. **§8.5 "none was found" contrary source.** The §6 preamble ("Implementations are REQUIRED to derive the same results…") is the contrary source; the report quotes it in §3 and acknowledges the alternative in §12 item 1. The sentence should say the directional reading is the report's interpretation, contested by the preamble, not that no contrary source exists.
4. **§5 "differ only in the BasicConstraints pathLenConstraint value" / "the only variable at DER level."** The anchor serials differ (`absent=1000`, `pl1=1001`, `pl0=1000`) and the TBS/signature differ. The serial is not path-validation-relevant, and the ICA/EE DER are constant, so the control remains sound; the phrase should be "the only path-validation-relevant variable."
5. **§8.2 OpenSSL quote.** `CN=Frontier Root pl0` is the `c17` anchor; the sweep's errors are `CN=Sweep Root` at depth 2/3. Correct the quote.
6. **§7 "the correct-parent chain fails at the path-length check (because depth is incremented unconditionally)."** This is true for `A2`/`B2`/`T3` (H3-specific), but for `C2_si_pl0` the failure at `C_si` is expected under H1 too (C_si's own `pathLen=0` bounds the real intermediate `C_d_si`). Distinguish the cells.
7. **§7 T3/T5 behavioural pair.** T3 and T5 are not shape-matched; T4/T5 are. Use T4/T5 (and/or A1/A2, B1/B2) for the masking argument.
8. **§14 "neither was performed here."** `frontier.cli validate` was performed and passed; only `frontier.promotion` and the independent review were not performed in the worktree.
9. **§14 "closed by execution" for the c11 signature class.** The report's own limitation 4 says the exact per-cell precedence was not separately witnessed. My AKI perturbation now witnesses it; the report should either incorporate that or say "explained by source and a controlled perturbation", not "closed by execution" on the recorded cell.
10. **The "six corrections" count is incomplete.** Add the RFC line-number correction, the README §6.1.1 misattribution, the `minimal_matrix.py` "END of the list" comment, the §8.2 `CN` misattribution, and the anchor-serial "only variable" precision. The presentation-order correction (v) should be removed, leaving the true corrections and the additional ones.

---

## 7. Findings requiring correction before promotion

1. **Withdraw or rewrite correction (v)** and the associated §7/§8.5/§11.5 presentation-order claims. The high-level `certvalidator.CertificateValidator` is order-independent and matches H1; the low-level `validate_path` requires the caller to supply the path in order, and the reversed probe is an invalid path. The "LIFO, no backtracking" mechanism is unsupported by `path.py`/`registry.py`.
2. **Correct the RFC line-number locators.** The quotations are verbatim; the lines are `splitlines()` indices. Use the actual LF lines in §2.1 (4100, 4113, 4431, 4836, 4840, 4995, 5018). This is the same class of defect the repository treats as a false citation; the citation test does not catch it.
3. **Correct the §8.2 OpenSSL quote** from `CN=Frontier Root pl0` to the sweep's `CN=Sweep Root` at the appropriate depth, or cite the sweep's own evidence file.
4. **Soften §8.5's conformance conclusion.** Replace "inside the permitted envelope" / "none was found" with "consistent with the directional reading of §6.2, but contested by the §6 preamble's same-results requirement; no violation is established." The finding should stay `candidate` until the textual question is adjudicated.
5. **Rewrite §8.5's "all verdict-neutral except the policy one" and "13 admissible comparison cells."** The former is inconsistent with (i) and (iii); the latter mislabels three pyca `signature` cells as admissible. Use "13 model-fit cells; pyca's three are signature-class and inadmissible as path-length evidence."
6. **Scope the `vrf`/`msn` reconciliation.** Correct the `vrf.promotion_decision` and the `msn.terminal_reason`; clarify whether `vrf.epistemic_status` and `msn.status` need changing; state that `frontier.validate` passed but `frontier.promotion` and the independent review were not performed in the worktree. Note the remaining fnd blockers (deliberateness, errata/ITU-T) and the stale rustls-webpki `promotion_blockers`.
7. **Add the missed corrections:** README §6.1.1 -> §6.1; `minimal_matrix.py` "anchor ends up at the END of the list" (it is at index 0); anchor "differ only" -> "only path-validation-relevant variable"; T3/T5 -> T4/T5 for the matched masking pair; distinguish `C2`'s H1-expected pathLen from the H3-specific `A2`/`B2`/`T3`/`c11` cases.
8. **Upgrade the pyca masking evidence.** My AKI-perturbation experiment is a direct witness that the `signature` class masks `path_len` on `C2`, `A2`, `B2`, `c11`, `c13`; the report's limitation 4 and unresolved item 5 can be narrowed. Add the experiment as evidence, with the exact method (rebuild the child with a random AKI, sign with the true issuer, verify the signature, run pyca).

---

## 8. Strongest counterargument

The strongest counterargument to the report's **secondary** finding is the certvalidator presentation-order claim. The report's probe feeds the low-level `certvalidator.validate_path` a path whose intermediates are reversed. `validate_path` walks the supplied path in order and checks each certificate's signature against the previous certificate; the reversed list is not a valid certification path. The high-level `CertificateValidator`, which is certvalidator's actual path builder, produces the same verdicts for forward and reversed intermediate lists and matches H1 on every tested case. The "LIFO, no backtracking" claim is unsupported by the source (`registry._walk_issuers` recurses; `path.find_issuer` is first-match over the given path). Therefore correction (v), §8.5 effect (iii), and the §11.5 limitation are wrong; the certvalidator H1 fit is robust and order-independent. This does not refute the core anchor/counting results, but it removes one of the report's claimed corrections and one of its stated limitations.

The strongest counterargument to the report's **classification** is textual: §6 says implementations are "REQUIRED to derive the same results", while §6.2's MAY-augment is scoped to paths that begin with a particular trust anchor and its "minimum conditions" sentence. The report adopts the permissive directional reading, acknowledges the contrary G11 reading in §12 item 1, but then says in §8.5 that no contrary source was found and that over-strictness is "inside the permitted envelope". The §6 preamble is that contrary source. The correct status is "the measurements do not establish a violation; the conformance classification is contested and unresolved", not "permitted". The report's own recommendation to keep the finding at `candidate` is consistent with this; the §8.5 prose should be too.

---

## 9. Conclusion

- **Surviving claim reproduced:** yes. The anchor observation is reproduced on pyca 50.0.1, certvalidator 0.11.1, OpenSSL 3.6.5 (default and strict) and Go 1.27.3, with the `{absent,1,0}` control and byte-identical ICA/EE DER at each depth. The minimal matrix is byte-identical. The self-issued counting split is 13/13 H1 for certvalidator/OpenSSL and 13/13 H3 for pyca/Go. `C2_si_pl0`, `T4` and `T5` reproduce; the pyca `signature` class is a masked path-length rejection, directly witnessed.
- **Violation claimed without warrant:** no. The report explicitly says "conformance observation, not a violation" and keeps `spec-violation` refuted. The issue is the reverse: §8.5 overstates the *permissive* reading and understates the §6 preamble's contrary text.
- **Verdict:** **REVISE**, not PASS and not FAIL. The measurements are sound and the recommendation to keep the finding at `candidate` is correct; the report must withdraw correction (v), fix the RFC line numbers and the §8.2 quote, correct the "admissible/verdict-neutral" wording, soften the conformance conclusion, and complete the reconciliation before any promotion.
