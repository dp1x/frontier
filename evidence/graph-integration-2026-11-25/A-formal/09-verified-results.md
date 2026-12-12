# Verified and Corrected Results — Current State

This file records what the execution operation has actually established, what remains under review, and what is blocked. It deliberately separates **measurement** from **interpretation** and **promotion**.

## Result table

| Mission | Verdict | Independent review | Integrated | What is established |
|---|---|---|---|---|
| SYN-01 FIPS 203 model | **COUNTEREXAMPLE FOUND** | **REVISE** — core proof confirmed, report corrected | Yes (`wt/integration`) | The extracted `EkCheck` model admits `okKey_all : ∀ k, okKey k (zeroEk k)`, including `k=5` and `k=0`. It is a signature-level gap (`k : Nat`, `EkTypeCheck := True`), not evidence that the FIPS 203 byte/bit model is wrong for k∈{2,3,4}. The formal gate also has a dead `PIPESTATUS` build-exit check, unpinned `lake update`, no transcript diff, and a schema-incomplete `vrf-2026-0017`. |
| INFRA-01 domains | **IMPLEMENTED** | **REVISE** — repaired; 11 domains accepted, invalid rejected | Yes | `DOMAINS` and the mission schema now accept 11 domains, including networking, OS, distributed systems, security, protocols, systems, numeric computing. Existing domains and invalid-domain rejection are tested. |
| INFRA-02 duplicate keys | **IMPLEMENTED** | **REVISE** — occurrence-count repair complete | Yes | Duplicate-key detector + 19-entry documented baseline. Default lint exits 0 with 19 deferred entries; `--strict` exits 1; missing/malformed baseline fails closed; `msn-2026-0023`'s null duplicate is removed and its real terminal reason is preserved. |
| SYN-09 `frontier.execute` | **IMPLEMENTED** | **REVISE** — repairs complete; 11 tests, provenance guard, 247 full-suite pass | Yes | Baseline `timeout_s=1` blocked 10.47 s / 20.52 s because a descendant held the pipe; detached grandchildren survived; four credential pointers (`KUBECONFIG`, `NETRC`, `DOCKER_CONFIG`, `GIT_ASKPASS`) leaked; `~/.ssh/id_ed25519`/`~/.docker/config.json` readable; filesystem/network unrestricted. The fix adds Job Object/`killpg`, temp-file capture, tree kill, and 6 tests. The review found a probe path bug, overclaiming docs, and vacuous beacon assertions; repair is running. |
| SYN-04 X-Wing/HPKE | **CORRECTED** | **REVISE** — conclusion confirmed, report precision corrections | Evidence only | `fnd-2026-0008`'s HPKE half is invalid as RFC 9180 evidence: 0/10 recorded fields match a correct schedule; `oracle.go` does not import CIRCL HPKE; unmodified CIRCL HPKE produces different ct/export. The X-Wing combiner half survives 3/3 draft KATs and 10/10 recorded vectors. |
| SYN-07 canonical CBOR | **CORRECTED** | **REVISE** — core confirmed; ciborium counterexample | Yes | The historical 111-vector corpus is blind: only 3 vectors discriminate, and the committed canonical values are §4.2.3 on 111/111. cbor2 6.1.4 and ciborium 0.2.2 canonical modes implement §4.2.3, not §4.2.1. cbor-x has no canonical mode. The reviewer found ciborium's `{-129, 1000}` counterexample; repair is running. |
| SYN-02 X.509 PathLen | **REPRODUCED** | **REVISE** — presentation-order claim withdrawn, locators fixed | Yes | Committed minimal matrix regenerates byte-identically. 4/4 cores and 5/5 configurations enforce the anchor's own pathLen; the `absent` control passes. Self-issued counting splits 2-2: certvalidator/OpenSSL H1; pyca/Go H3. `C2_si_pl0` pyca `signature` is a masked pathLen rejection. `fnd-2026-0016` is reproduced but remains candidate; the promotion assertion in `msn-2026-0022`/`vrf-2026-0018` is false. No violation. |
| SYN-06 TLS close-path | **DIVERGENT** | **REVISE** — core confirmed, four report errors | Yes | 32/32 cells over 160 runs. Python default returns clean EOF for C1/C2/C2b; Python strict/BIO raises `SSLEOFError` but cannot say how much was lost; Go distinguishes boundary vs mid-record but not close_notify vs boundary truncation. No receiver distinguishes both axes. C4/C4b meet the §6.1 ignore-MUST. The review found alert/count/control corrections; repair is running. |
| SYN-14 CMS signedAttrs | **DIVERGENT** | **REVISE** — report corrected; no violation claimed | Yes | 33 fixtures. OpenSSL 3.6.5 RSA path preserves received SET OF order; Ed25519 path DER-sorts. BER-indefinite and non-minimal lengths are canonicalised. Duplicate/multi-value messageDigest is rejected before signature. Trailing bytes are ignored by OpenSSL, rejected by asn1crypto strict. No RFC 5652 violation claimed. |
| SYN-15 cross-ISA ML-KEM | **REPRODUCED** | **REVISE** — core confirmed, counting/claim corrections | Yes | 6 cohorts, 30 rows, 240 reported comparisons (95 independent), 0 mismatches; Go arm64, Go amd64 under Windows x64 emulation, pyca/OpenSSL, RustCrypto. The reviewer confirmed the digests and found C3 is a no-op, the comparison lacks a completeness gate, and the "AVX2" claim is wrong; repair is running. |
| SYN-03 ML-DSA | **REPRODUCED** | **REVISE** — scoped to bounded acceptance result | Yes | 150/150 edge-case cells matched FIPS-204-derived expectations; 0 FAIL/DIVERGENT. Go vs OpenSSL deterministic signatures are byte-identical; 10,356 single-byte flips with no unexpected acceptance. No violation, no malleability found. ACVP and a third code base remain untested. |
| SYN-12 SQLite WAL | **CONFIRMED (process-kill only)** | **REVISE** — core reproduced; report corrections | Yes | 25/25 matrix cells, 4,337 acknowledged transactions, 0 acknowledged commits lost, 34/34 integrity ok; mid-checkpoint kill recovered 2,000 rows. FULL/NORMAL/OFF identical under process kill, as expected. The reviewer found the commit-race labels are configured (measured 41-59 ms), R3 WAL size is 5.15 MB, the snapshot claim is false, and the oracle is presence-only; repair is running. Power-loss/xSync remains NOT_TESTED. |
| SYN-08 COSE duplicate labels | **CONFIRMED** | **REVISE** — §3 primary, `a0` withdrawn | Yes | 64 cells; pycose 10/13 parsed/processed, 7/13 verify True; go-cose 13/13 duplicate-key rejection. |

## Corrected prior conclusions

1. **`fnd-2026-0008` HPKE half:** invalid as RFC 9180 conformance evidence. The X-Wing combiner half survives. This is the strongest correction of the operation.
2. **`fnd-2026-0016` status:** reproduced and extended, but still candidate. `msn-2026-0022`/`vrf-2026-0018` claim a promotion that never happened and that `rev-2026-0021` refused.
3. **CBOR canonical claims:** the historical corpus measured §4.2.3, not §4.2.1. Canonical modes agree on §4.2.3; ciborium has a known `canonical_len` counterexample.
4. **FORMAL-208:** the model is a conservative superset (`okKey_all`), and the formal gate has a dead build-exit check. The proof is real; the parameter domain is not constrained.
5. **`frontier.execute`:** the timeout was a lower bound, descendants survived, and the credential/env filter was not a boundary. The fix closes the timeout/descendant defects; filesystem, network, and credential-file access remain open.
6. **SQLite WAL:** application-crash durability is confirmed for the tested cells; the power-loss/xSync question remains open.

## Not executed / blocked

| Mission | Status | Blocker |
|---|---|---|
| SYN-05 QUIC/QPACK | Not executed | No local QUIC/QPACK implementation cohort; normative reframing exists, but a differential needs at least two parsers. |
| SYN-10 C11 atomics | Not executed | No gcc/clang/MSVC on PATH; native ARM64/x86-64 comparison required. |
| SYN-11 Raft election | Deferred | Deterministic multi-implementation harness not built. |
| SYN-13 IPv6 headers | Not executed | No parser cohort installed; a cleanroom-only result would not meet the differential requirement. |
| SYN-08 COSE | Running | Worker still active. |

## Promotion status

Nothing has been promoted to the canonical graph. No result has been committed or pushed. The operation's evidence lives in `reports/`, `evidence/`, and `wt/`; promotion requires a separate graph-artifact pass with IDs, links, and independent review.
