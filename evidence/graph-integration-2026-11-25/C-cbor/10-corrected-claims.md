# Corrected Claims

This file records what the execution operation changed about prior Frontier conclusions. It does not promote anything; it identifies what must be re-read.

## 1. `fnd-2026-0008` — HPKE half invalid as RFC 9180 evidence

**Prior:** `verified_conclusion` for X-Wing + HPKE byte-exact agreement with CIRCL v1.6.5.

**Corrected:** the HPKE half is contaminated. `exp-2026-0024` uses a non-RFC key schedule:
`suite_id = "KEM"||647A||"KDF"||0002||"AEAD"||0001` (16 B), a declared KDF 0x0002 while running SHA-256, a missing `info_hash` and mode byte, an `enc`-prefixed `key_schedule_context` (1,173 B vs 65), TLS-style length prefixes, `Extract(zero, ss)` instead of `LabeledExtract`, a double-derived `exporter_secret`, and `"exp"` instead of `"sec"`.

**Evidence:** 0/10 recorded fields match a correct RFC 9180 reference; `oracle.go` does not import CIRCL HPKE; unmodified CIRCL HPKE produces `ct = 4dde6148…` / `export = 18c34123…`, not the recorded `cedef1e3…` / `fc7a1b15…`. The RFC reference reproduces A.1.1 and 128 bundled vectors; `cryptography` HPKE agrees 32/32.

**Survives:** the X-Wing combiner half — 3/3 draft-11 Appendix C KATs and 10/10 recorded vectors, using pyca primitives, no CIRCL.

**Action:** re-read `fnd-2026-0008`, `exp-2026-0024`, `obs-2026-0032`, `rev-2026-0008`, `vrf-2026-0009`, `rpr-2026-0008`, `rpt-2026-0007`, `rpt-2026-0008`, `rpt-2026-0017`, and `spc-2026-0002` (RFC 9380 misdescription). Do not promote the HPKE half.

## 2. `fnd-2026-0016` — reproduced, still candidate, no violation

**Prior:** candidate pathLen interop observation; `msn-2026-0022`/`vrf-2026-0018` claim promotion.

**Corrected:** the committed minimal matrix regenerates byte-identically. 4/4 cores and 5/5 configurations enforce the trust anchor's own `pathLenConstraint`; the `absent` control passes. This is RFC 5280 §6.2's named behavior, a conformance observation. Self-issued counting splits 2-2: certvalidator/OpenSSL count one (H1), pyca/Go count all (H3). `C2_si_pl0` pyca `signature` is a masked pathLen rejection. No violation.

**Action:** keep `candidate`; correct the promotion assertion in `msn-2026-0022`/`vrf-2026-0018`; commission the required independent review before any promotion; split the four sub-claims.

## 3. CBOR canonical claims — §4.2.3, not §4.2.1

**Prior:** `fnd-2026-0013` rejected because 108/111 vectors could not distinguish the rules; a three-lineage canonical agreement was claimed.

**Corrected:** the committed corpus is structurally blind: only 3 vectors discriminate, and the committed canonical values are §4.2.3 on 111/111. A repaired 18-vector corpus shows cbor2 6.1.4 canonical = §4.2.3, ciborium 0.2.2 = §4.2.3 on 11/11 but **§4.2.1 on a counterexample** (`{-129: 1, 1000: 0}` → `a2 1903e8 00 3880 01`; root cause `canonical_len` returns 3 for `[-256,-129]`), and cbor-x 1.6.9 has no canonical mode. The general "every canonical form is §4.2.3" claim is withdrawn; the claim is corpus-scoped.

## 4. FORMAL-208 — conservative superset, weaker gate

**Prior:** "kernel-accepted bounded-index model of §7.2."

**Corrected:** the extracted model admits `okKey_all : ∀ k, okKey k (zeroEk k)`, including `k=5` and `k=0`. This is a signature-level gap (`k : Nat`, `EkTypeCheck := True`), not evidence that the byte/bit model is wrong for k∈{2,3,4}. The formal gate regenerates `axioms.txt` without diffing it, runs `lake update` unpinned, has no independent `.olean` replay, does not build the arithmetic probe, and has a dead `PIPESTATUS` build-exit check.

## 5. `frontier.execute` — timeout and credential boundary

**Prior:** "env-scrubbed subprocess with a timeout."

**Corrected:** the timeout was a lower bound (10.47 s / 20.52 s for `timeout_s=1`) because a descendant held the pipe; detached grandchildren survived; four credential pointers leaked; `~/.ssh/id_ed25519` and `~/.docker/config.json` were readable; filesystem and localhost network were unrestricted. The fix kills the process tree and bounds the timeout, but it is not a sandbox.

## 6. SQLite WAL — process-kill only

**Prior:** WAL durability was rejected as a config advisory.

**Corrected:** under process kill, 25/25 cells passed, 4,337 acknowledged transactions, 0 acknowledged commits lost, 34/34 integrity ok. FULL/NORMAL/OFF behave identically because unsynced WAL bytes survive in the OS page cache. This is application-crash evidence, not power-loss, OS-crash, or xSync evidence.

## 7. CMS — algorithm-specific TBS order

**Corrected:** OpenSSL 3.6.5's RSA path preserves received `signedAttrs` order; its Ed25519 path DER-sorts. BER-indefinite and non-minimal lengths are canonicalised; duplicate/multi-value `messageDigest` is rejected before signature; trailing bytes are ignored by OpenSSL and rejected by asn1crypto strict. No RFC 5652 violation is claimed; §5.4's verifier reading is preserved as an interpretive alternative.

## 8. COSE — pycose §9 nonconformance

**Corrected:** pycose 1.1.0 parses and processes 10/13 duplicate-bearing fixtures and `verify_signature()` returns True for a signature binding the raw duplicate bytes; go-cose v1.3.0 rejects 13/13. One separate pycose empty-protected-map issue (`a0` vs `b''`) and a tstr `"alg"` alias are recorded separately. Environment confounder: pycose 1.1.0 cannot decode under cbor2 6.1.4; the isolated venv uses cbor2 5.6.5.

## 9. Cross-ISA ML-KEM — reachable cohorts only

**Corrected:** 6 cohorts, 30 rows, 95 independent comparisons, 0 mismatches. Go arm64, Go amd64 under Windows x64 emulation, pyca/OpenSSL, RustCrypto. C3 is a no-op build variant; the "AVX2" claim was wrong; native x86-64, Linux/ELF, AArch64 crypto extensions, ML-KEM-1024, and non-deterministic encapsulate remain untested.

## 10. ML-DSA — no violation found

**Corrected:** 150/150 edge-case cells matched FIPS-204-derived expectations; 0 FAIL/DIVERGENT. Go vs OpenSSL deterministic signatures are byte-identical; 10,356 single-byte flips produced no unexpected acceptance. No malleability through the tested hint channel. ACVP and a third code base remain untested.

## 11. TLS close-path — API divergence, not a TLS inability

**Corrected:** no tested receiver distinguishes both axes through one API. Python default returns clean EOF for C1/C2/C2b; Python strict/BIO raises `SSLEOFError` but cannot say how much was lost; Go distinguishes boundary vs mid-record but not close_notify vs boundary truncation. The divergence is an API-policy choice; OpenSSL's C-level error distinguishes proper close from truncation. C4/C4b meet the §6.1 ignore-MUST.
