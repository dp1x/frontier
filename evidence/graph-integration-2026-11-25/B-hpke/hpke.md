# HPKE execution report — X-Wing/HPKE re-anchoring

**Operation:** `frontier-exec-2026-11-25`
**Worktree:** `C:\Users\Dhane\frontier-execution\2026-11-25\wt\hpke` (branch `exec/2026-11-25-hpke`, HEAD `f961b7d`, unmodified)
**Worker role:** execution agent (HPKE)
**Date of execution:** 2026-11-25
**Revision:** 2 — corrected against `reviews/hpke-review.md` (independent review, verdict REVISE, conclusion confirmed). Changes: deviation count stated precisely (11 tabulated + the `Nh` deviation = 12), all four annotated lengths corrected, the CIRCL export comparison attributed to the audit's Python `py_exporter`, the downstream correction list extended, and the strongest counterargument added (§12).
**Status: CORRECTED** — the HPKE half of `fnd-2026-0008` is **invalid** as RFC 9180 conformance evidence. It is differential agreement between two implementations of the same non-RFC key schedule, and it was never produced by CIRCL's HPKE implementation. The X-Wing combiner half (`exp-2026-0023`) survives independent re-verification against the draft's own KATs.

---

## 1. Task

Determine whether `fnd-2026-0008`'s HPKE half is genuine RFC 9180 conformance or self-agreement on a non-RFC key schedule:

1. Extract the recorded `suite_id`, `key_schedule_context`, `exporter_secret`, KDF codepoints and vector counts from `exp-2026-0024`, `fnd-2026-0008` and the preserved test spec.
2. Compare them against the RFC 9180 §5.1 primary text (fetch, hash, quote).
3. Use `cryptography` 50.0.1 HPKE as an independent RFC implementation, plus a minimal RFC 9180 reference built from HKDF-SHA256 + AES-128-GCM, and validate both against RFC 9180 Appendix A vectors.
4. Separate the X-Wing combiner half from the HPKE half and classify the previous 10/10.
5. Do not claim a standards violation without the exact normative text.

## 2. Exact files inspected

Repository artifacts (worktree, read-only use):

- `knowledge/experiments/exp-2026-0024.yaml` — HPKE Base-mode wrapping matrix
- `knowledge/experiments/exp-2026-0023.yaml` — X-Wing combiner matrix
- `knowledge/findings/fnd-2026-0008.yaml` — the finding under test
- `knowledge/process-findings/spec-2026-10-03/xwing-hpke-test-spec.md` — prior test-archaeology spec
- `knowledge/observations/obs-2026-0030.yaml`, `obs-2026-0031.yaml`, `obs-2026-0032.yaml`
- `knowledge/reviews/rev-2026-0008.yaml`, `knowledge/reproducers/rpr-2026-0008.yaml`, `knowledge/verifications/vrf-2026-0009.yaml`
- `knowledge/specifications/spc-2026-0002.yaml`, `knowledge/hypotheses/hyp-2026-0014.yaml`
- `knowledge/reports/rpt-2026-0007.yaml`, `rpt-2026-0008.yaml`, `rpt-2026-0017.yaml`, `knowledge/notes/msn-2026-0009.md` (downstream repetition of the attribution, §11 item 5)
- `C:\Users\Dhane\frontier-execution\2026-11-25\reviews\hpke-review.md` and `evidence/hpke-review/` (independent review, revised against in this version)

Recorded harness source and output (canonical checkout, read-only; listed for provenance, not edited):

- `C:\Users\Dhane\frontier\.scratch\msn-2026-0009\hpke_ref.py` (5,202 B)
- `C:\Users\Dhane\frontier\.scratch\msn-2026-0009\full_audit.py` (11,567 B)
- `C:\Users\Dhane\frontier\.scratch\msn-2026-0009\oracle_src\oracle.go` (12,575 B), `oracle_src\xwing\xwing.go` (7,942 B), `oracle_src\go.mod`, `oracle_src\go.sum`
- `C:\Users\Dhane\frontier\.scratch\msn-2026-0009\full_audit.json` (28,399 B), `full_audit_summary.json` (498 B)

Implementation sources inspected:

- `C:\Users\Dhane\go\pkg\mod\github.com\cloudflare\circl@v1.6.5\hpke\{hpke.go,algs.go,genericnoauthkem.go}`
- `C:\Users\Dhane\go\pkg\mod\github.com\cloudflare\circl@v1.6.5\kem\xwing\{xwing.go,scheme.go}`
- `C:\Users\Dhane\frontier\.venv\Lib\site-packages\cryptography\hazmat\primitives\hpke.py`

## 3. Specification and source references

| Source | Location | Bytes | SHA-256 | Retrieved |
|---|---|---|---|---|
| RFC 9180 (primary text) | <https://www.rfc-editor.org/rfc/rfc9180.txt> | 192,749 | `F45A8B7C30231B26D668B1E8168074E5AB514B174D656B67E859895117F1F8F6` | 2026-11-25 |
| draft-connolly-cfrg-xwing-kem-11 | <https://www.ietf.org/archive/id/draft-connolly-cfrg-xwing-kem-11.txt> | 61,105 | `1353F61F0D706199D86B6802EAB83CABBB5195B2D99FB35BCA20F5E4F83DB786` | 2026-11-25 |
| RFC 9180 test-vector corpus (as bundled by CIRCL v1.6.5) | `…\circl@v1.6.5\hpke\testdata\vectors_rfc9180_5f503c5.json.gz` | 1,692,035 (gz) | `99195F41E2E113AE99C7D85B34DFF8D9F9E151A9EAD397ABABC0D925265A2310` | local module cache |
| same corpus, decompressed | `evidence/hpke/circl_vectors_rfc9180.json` | 5,892,257 | `61FC662F01996CD06D713DACF5E133167BD309A1F329442D53F1E21A47B3EDE6` | derived |
| verbatim RFC excerpts used below | `evidence/hpke/rfc9180_excerpts.txt` | 7,481 | `D5DBD4DBBD1BDA65ACFD3D6CDE942BD3AFBED6F8AF5D6455FD6190FAECC3943D` | derived |
| RFC 9380 (title check for §11 item 5) | <https://www.rfc-editor.org/rfc/rfc9380.txt> | 359,795 | `A2E6AB02B2117D6F52AC293020857752972B2E23AE005C33F612E40436FF4B6D` | 2026-11-25 |

Normative text (verbatim from the fetched RFC 9180):

- §4, `LabeledExpand`:
  ```
  def LabeledExpand(prk, label, info, L):
    labeled_info = concat(I2OSP(L, 2), "HPKE-v1", suite_id,
                          label, info)
    return Expand(prk, labeled_info, L)
  ```
  There is **no** label-length prefix and **no** info-length prefix; `suite_id` is a fixed field, not part of `info`.
- §5.1, `suite_id`:
  ```
  suite_id = concat(
    "HPKE",
    I2OSP(kem_id, 2),
    I2OSP(kdf_id, 2),
    I2OSP(aead_id, 2)
  )
  ```
- §5.1, `KeySchedule`:
  ```
  psk_id_hash = LabeledExtract("", "psk_id_hash", psk_id)
  info_hash = LabeledExtract("", "info_hash", info)
  key_schedule_context = concat(mode, psk_id_hash, info_hash)

  secret = LabeledExtract(shared_secret, "secret", psk)

  key = LabeledExpand(secret, "key", key_schedule_context, Nk)
  base_nonce = LabeledExpand(secret, "base_nonce",
                             key_schedule_context, Nn)
  exporter_secret = LabeledExpand(secret, "exp",
                                  key_schedule_context, Nh)
  ```
- §5, Table 1: `mode_base = 0x00`.
- §5.3: `Context.Export(exporter_context, L) = LabeledExpand(self.exporter_secret, "sec", exporter_context, L)` — label `"sec"`, not `"exp"`.
- §7.1, Table 2: each DHKEM variant fixes its own KDF: P-256 → SHA-256, P-384 → SHA-384, P-521 → SHA-512, X25519 → SHA-256, X448 → SHA-512.
- §7.2, Table 3: `0x0001 = HKDF-SHA256`, `0x0002 = HKDF-SHA384`; §7.3: `0x0001 = AES-128-GCM`.

X-Wing draft-11: §5.2 `expandDecapsulationKey` = `SHAKE256(sk, 96*8)` split `[0:32]`/`[32:64]`/`[64:96]`; §5.3 `Combiner = SHA3-256(ss_M || ss_X || ct_X || pk_X || XWingLabel)`, `XWingLabel = 5c2e2f2f5e5c`; §5.5 `Decapsulate`; §5.6 `DeriveKeyPair(ikm) = GenerateKeyPairDerand(SHAKE256(ikm, 32*8))`; §7 `0x647a`, Nsecret 32 / Nenc 1120 / Npk 1216 / Nsk 32, Auth: no; Appendix C = 3 KEM vectors, no HPKE vectors.

## 4. Hypothesis

- **H1 (under test):** the recorded 10/10 HPKE agreement is RFC 9180 conformance, because CIRCL v1.6.5 and the Python reference independently implement RFC 9180 §5.1.
- **H2 (competing):** the recorded 10/10 is agreement between two implementations of the *same non-RFC* construction, and CIRCL's HPKE code path was never executed.

H2 was formulated before any measurement from two facts visible at the outset: the recorded `suite_id` is `"KEM"||0x647A||"KDF"||0x0002||"AEAD"||0x0001` and `oracle.go`'s HPKE operation is a hand-written key schedule over stdlib `crypto/aes` + `crypto/hmac` + `crypto/sha256`.

## 5. Method

1. **Extraction.** Read the recorded values from `exp-2026-0024`, `obs-2026-0032`, `hpke_ref.py` and `oracle.go`; transcribe them into a comparison table (§7).
2. **Primary text.** Fetch RFC 9180 and draft-11; hash; extract the normative functions verbatim; cite by section.
3. **Independent RFC reference.** Wrote `evidence/hpke/rfc9180_ref.py`: HKDF via `hmac`/`hashlib`, `LabeledExtract`/`LabeledExpand`, `KeySchedule`, Seal/Open, Export, DHKEM ExtractAndExpand for P-256/P-384/P-521/X25519/X448. Only AEAD and ECDH come from `cryptography`.
4. **Reference validation.** Ran it against RFC 9180 Appendix A.1.1 (transcribed verbatim from the fetched text) and against all 128 vectors of the bundled RFC 9180 corpus.
5. **Independent-implementation cross-check.** Used `cryptography.hazmat.primitives.hpke` (Rust/OpenSSL-backed) both as decryptor of an RFC-derived ciphertext and in a 32-vector two-way exchange with the reference (X25519 and P-256 suites).
6. **Replay of the recorded construction.** Rebuilt `oracle.go` from source (Go 1.27.3, CIRCL v1.6.5 from the local module cache, offline), validated the rebuild against the recorded values, then replayed the recorded key schedule in Python and compared it field-by-field with the RFC schedule on the identical inputs.
7. **CIRCL's real HPKE.** Built a helper against unmodified `circl/hpke` and ran Base mode with the recorded X-Wing public key and encapsulation seed, comparing its output with both the RFC reference and the recorded values.
8. **X-Wing half.** Verified draft-11 Appendix C KATs and the 10 recorded vectors with pyca primitives only (ML-KEM-768, X25519, SHA3-256), no CIRCL.

Controls: the same script that reports divergence for the recorded construction reproduces RFC 9180 A.1.1 and 128/128 corpus vectors exactly; the oracle rebuild is rejected if it fails to reproduce the recorded `ss`/`ct` prefix.

## 6. Actual commands executed

All Python runs with `PYTHONDONTWRITEBYTECODE=1`, from `C:\Users\Dhane\frontier-execution\2026-11-25\evidence\hpke`:

```pwsh
# primary sources
Invoke-WebRequest https://www.rfc-editor.org/rfc/rfc9180.txt -OutFile rfc9180.txt
Invoke-WebRequest https://www.ietf.org/archive/id/draft-connolly-cfrg-xwing-kem-11.txt -OutFile draft-connolly-cfrg-xwing-kem-11.txt
# corpus: decompress the CIRCL-bundled RFC 9180 vector file from the Go module cache

C:\Users\Dhane\frontier\.venv\Scripts\python.exe -B corpus_check.py               # RFC reference vs A.1.1 + 128 corpus vectors
C:\Users\Dhane\frontier\.venv\Scripts\python.exe -B crosscheck_cryptography.py    # reference vs cryptography 50.0.1
C:\Users\Dhane\frontier\.venv\Scripts\python.exe -B xwing_check.py                # draft-11 KATs + recorded X-Wing vectors
C:\Users\Dhane\frontier\.venv\Scripts\python.exe -B replay_recorded_hpke.py       # recorded schedule vs RFC schedule
C:\Users\Dhane\frontier\.venv\Scripts\python.exe -B circl_hpke_check.py           # CIRCL's real HPKE vs recorded
```

Go helpers (scratch `R:\hpke-exec`, deleted afterwards; sources archived in `evidence/hpke/go_sources/`):

```pwsh
# oracle rebuild: copy of .scratch/msn-2026-0009/oracle_src (unmodified)
$env:GOFLAGS="-mod=mod"; $env:GOPROXY="off"; $env:GOSUMDB="off"; go build -o oracle_rebuilt.exe .
# CIRCL HPKE helper (evidence/hpke/go_sources/circl_hpke_main.go)
$env:GOFLAGS="-mod=mod"; $env:GOPROXY="off"; $env:GOSUMDB="off"; go build -o circl_hpke.exe .
```

Environment (`evidence/hpke/environment.txt`): Python 3.11.15, `cryptography` 50.0.1, Go 1.27.3 `windows/arm64`, CIRCL v1.6.5 from the local module cache, Windows NT 10.0.26100.0, ARM64.

No repository files were modified: `git status --porcelain` in the worktree is empty; no patch file is produced.

## 7. Recorded values and the RFC comparison

### 7.1 What was recorded, exactly

| Field | Recorded value (source) |
|---|---|
| `suite_id` | `"KEM" ‖ 0x647A ‖ "KDF" ‖ 0x0002 ‖ "AEAD" ‖ 0x0001` = `4b454d647a4b44460002414541440001` (16 B) — `exp-2026-0024` design step 2, `hpke_ref.py:20-24`, `oracle.go:226-230` |
| `psk_id_hash` | empty string `""`, not a labeled extract — `exp-2026-0024` design step 2, `oracle.go:233` (`// Empty PSK (Base mode): psk_id_hash = "" (not SHA256(""))`) |
| `key_schedule_context` | `enc ‖ suite_id ‖ psk_id_hash ‖ info` — `exp-2026-0024`, `hpke_ref.py:78`, `oracle.go:235-238` |
| `secret` | `HKDF-Extract(zero_salt, shared_secret)` |
| `key`, `base_nonce` | `HKDF-Expand-Label(secret, "key"/"base_nonce", ksc, 16/12)` with an RFC 8446-style `HkdfLabel` (2-byte L, 1-byte label length, 2-byte info length) |
| `exporter_secret` | `HKDF-Extract(zero_salt, HKDF-Expand-Label(secret, "exp", ksc, 32))` — a second extract |
| export | `HKDF-Expand-Label(exporter_secret, "exp", ctx, L)` — label `"exp"` |
| KDF codepoint | declared `0x0002` (= HKDF-SHA384 per RFC 9180 §7.2) while running HMAC-SHA256 |
| AEAD codepoint | `0x0001` (AES-128-GCM) — correct |
| KEM codepoint | `0x647A` (X-Wing) — matches draft-11 §7 |
| Vector counts | 10 HPKE vectors; 10 combiner vectors; 48 mutation cells; 3 draft KATs; 128 RFC 9180 corpus vectors (96 supported + 32 export-only) |
| Recorded sizes | `exp-2026-0024` declares `info` "32 bytes", `aad` "18 bytes", `pt` "52 bytes", `exp_ctx` "14 bytes"; the "68 bytes (52-byte pt + 16-byte tag)" ciphertext claim is in `fnd-2026-0008:57`, not in the experiment |

Measured input sizes from the harness constants (`INFO_HEX`, `AAD_HEX`, `PT_HEX`, `EXP_CTX_HEX` in `full_audit.py`) are **37 / 20 / 54 / 13 bytes**, ciphertext 70 bytes. **All four** annotated lengths in `exp-2026-0024` are wrong (32→37, 18→20, 52→54, 14→13), and the finding's 68-byte ciphertext figure is wrong by 2 (measured 70). Because `info` is 37 bytes and `enc` is 1120 bytes, the recorded `key_schedule_context` is **1,173 bytes** — not the 1,166 bytes stated in the process-finding and repeated in `rpt-2026-0017`; that figure assumed a 30-byte `info`. The structural conclusion in both is unaffected.

### 7.2 Field-by-field comparison with RFC 9180 §4/§5.1

| Property | Recorded construction | RFC 9180 | Consequence |
|---|---|---|---|
| `suite_id` prefix | `"KEM"` | `"HPKE"` (§5.1) | wrong domain-separation prefix |
| `suite_id` layout | `"KEM" ‖ kem ‖ "KDF" ‖ kdf ‖ "AEAD" ‖ aead` (16 B) | `"HPKE" ‖ kem ‖ kdf ‖ aead` (10 B) | three ASCII tags inserted, 6 extra bytes |
| KDF codepoint | `0x0002` (HKDF-SHA384) | `0x0001` (HKDF-SHA256) for the SHA-256 schedule actually used | codepoint/hash mismatch |
| `psk_id_hash` | `b""` | `LabeledExtract("", "psk_id_hash", "")` = 32 B | field absent |
| `info_hash` | absent | `LabeledExtract("", "info_hash", info)` = 32 B | field absent |
| `mode` byte | absent | `0x00` (Base) prepended | field absent |
| `key_schedule_context` | `enc ‖ suite_id ‖ psk_id_hash ‖ info` (1,173 B) | `mode ‖ psk_id_hash ‖ info_hash` (65 B) | wrong inputs, structure and length |
| `secret` | `Extract(zero_salt, ss)` | `LabeledExtract(ss, "secret", psk)` = `Extract(ss, "HPKE-v1"‖suite_id‖"secret"‖psk)` | wrong salt/ikm roles and no labels |
| `LabeledExpand` framing | `I2OSP(L,2) ‖ len(label) ‖ "HPKE-v1"‖label ‖ len(info) ‖ info` (the RFC 8446 `HkdfLabel` struct with `"HPKE-v1"` prefixed to the label; no such struct exists in RFC 9180) | `I2OSP(L,2) ‖ "HPKE-v1" ‖ suite_id ‖ label ‖ info` | label/info length prefixes invented; `suite_id` moved out |
| `exporter_secret` | `Extract(zero_salt, Expand-Label(secret,"exp",ksc,32))` | `LabeledExpand(secret, "exp", ksc, Nh)` | extra extract |
| Export label | `"exp"` | `"sec"` (§5.3) | wrong label |
| `Nh` for the declared KDF | `exporter_secret` is 32 B | KDF `0x0002` fixes `Nh = 48` (§7.2) | 16 bytes short, independent of the extra extract |
| Mode coverage (not a deviation) | Base only | Base only tested | correct scope |

The first twelve rows of the table above are deviations; the thirteenth records scope, not a deviation. The count in the verdict (§11 item 1) is therefore **12 deviations: 11 in the original table plus the `Nh` length consequence of the declared KDF codepoint**.

Verified against the primary text (`evidence/hpke/rfc9180_excerpts.txt`). This is not a standards violation by any shipped implementation; it is a non-conforming **oracle** in the experiment harness.

### 7.3 Byte-level divergence on the recorded inputs (vec-00000001)

Inputs identical on both sides: `ss = b6e924fe…e37ad1` (32 B), `enc = dfce1c61…e0e41` (1,120 B), `info` 37 B, `aad` 20 B, `pt` 54 B, `exp_ctx` 13 B.

| Field | Recorded construction | RFC 9180 | Differing bytes |
|---|---|---|---|
| `suite_id` | `4b454d647a4b44460002414541440001` (16 B) | `48504b45647a00010001` (10 B) | length and content |
| `key_schedule_context` | 1,173 B | 65 B (`0070cdec…1a8da4e63`) | 1,173 / 1,173 |
| `secret` | `747540ae04be91d5d2f6ed66bb8e26ca2b6c3684519a36920eff209ae41bd983` | `1d8797e0ed171db446d2ffe282330931779f32e5bdb0edf4a71cf27c6113b619` | 32 / 32 |
| `key` | `7092103db2969feaef794702ab7379b4` | `ee0e0b9424b895ab9ecb7754eb4fac2e` | 16 / 16 |
| `base_nonce` | `419bff20673230566b94ad46` | `adab1e9432a15794c7f5f994` | 12 / 12 |
| `exporter_secret` | `f5067b3f0a1d26edee43ddd363221b8f85fa912775e05e017061c67dec6b005f` | `5c43f342af71d2497841c2d13bbb8388cc44896476cc3ded0aed25890789dc9a` | 32 / 32 |
| ciphertext | `cedef1e3537245ed…67053b45722741d8ce48a` | `4dde6148e2ad83b1…dad4c4ab94dd81ae0a9d5` | 69 / 70 |
| export (32 B, the audit's Python `py_exporter`; the audit records no CIRCL export) | `fc7a1b15eb01fdb6e45d0fd3f3a8572ee3ef9484b677dd524d114c67042ab468` | `18c34123d5ff84c8832249892ae99066d64d872c4dcca85110c4ef6f67f88e83` | 32 / 32 |

Across all 10 recorded vectors: `key_schedule_context` 1,173 vs 65 bytes (1,172–1,173 differing), `secret` 32/32, `key` 16/16, `base_nonce` 12/12 (11–12 differing), `exporter_secret` 32/32 (31–32), ciphertext 70/70 (69–70), export 32/32. **0 of 10 vectors match RFC 9180 on any field**, and the RFC key cannot open the recorded ciphertext in **0 of 10** cases. The seven per-field rows are not independent failures: all are downstream of the wrong `suite_id`/`key_schedule_context`, so this is one structural divergence observed seven ways, not 70 independent ones.

## 8. Results (per-cell)

| # | Cell | Status | Evidence |
|---|---|---|---|
| 1 | RFC reference vs RFC 9180 A.1.1 (enc, ss, ksc, secret, key, base_nonce, exporter_secret, ct seq 0, export) | **PASS** 10/10 checks | `corpus_check.log` |
| 2 | RFC reference vs RFC 9180 corpus (128 vectors, modes 0–3, KEMs P-256/P-521/X25519/X448, KDFs SHA-256/SHA-512, AEADs AES-128/256-GCM, ChaCha20Poly1305, export-only) | **PASS** 128/128 (96 supported + 32 export-only) | `corpus_check.log` |
| 3 | RFC reference vs `cryptography` 50.0.1 HPKE, two-way, X25519 + P-256, 32 vectors | **PASS** 32/32 | `crosscheck_cryptography.log` |
| 4 | RFC A.1.1 key schedule accepted by `cryptography` HPKE (empty AAD re-encryption) | **PASS** | `crosscheck_cryptography.log` |
| 5 | Oracle rebuild reproduces the recorded audit (ss, ct prefix, key, nonce, exporter, ciphertext) | **PASS** 60/60 checks | `replay_recorded_hpke.json` |
| 6 | Recorded key schedule reproduced locally from the recorded inputs | **PASS** 10/10 | `replay_recorded_hpke.json` |
| 7 | Recorded key schedule vs RFC 9180, per field, 10 vectors | **DIVERGENT** 0/10 match (all fields) | `replay_recorded_hpke.json` |
| 8 | RFC key opens the recorded ciphertext | **FAIL** 0/10 (expected: different key) | `replay_recorded_hpke.json` |
| 9 | CIRCL v1.6.5 `hpke` (unmodified) reproduces the same `enc` as the audit for the same pk/eseed | **PASS** 3/3 | `circl_hpke_check.json` |
| 10 | RFC reference reproduces CIRCL's real HPKE ciphertext and export byte-exactly | **PASS** 3/3 | `circl_hpke_check.json` |
| 11 | CIRCL's real HPKE output equals the recorded values (`circl_ciphertext`; for export, the audit's Python `py_exporter`, since no CIRCL export is recorded) | **FAIL** 0/3 (ct and export differ) | `circl_hpke_check.json` |
| 12 | Draft-11 Appendix C KATs (pk expansion + decapsulation + combiner), pyca primitives only | **PASS** 3/3 | `xwing_check.json` |
| 13 | Recorded X-Wing vectors: pk_X, ct_X, ss_X, ss_M and combiner recomputed independently | **PASS** 10/10 | `xwing_check.json` |
| 14 | `oracle.go` imports CIRCL's HPKE package | **FAIL (i.e. it does not)** — imports `crypto/aes`, `crypto/cipher`, `crypto/hmac`, `crypto/sha256`, `circl/dh/x25519`, `circl/kem/mlkem/mlkem768`, `xwing-oracle/xwing` | `oracle_imports.txt`; corroborated by `knowledge/notes/msn-2026-0009.md:48` ("implements HPKE Base mode wrapping manually using stdlib `crypto/aes`, …") |

The decisive row is 9–11. For vec-00000001, CIRCL's own HPKE produces `enc = dfce1c61…` (identical KEM encapsulation), `ct = 4dde6148e2ad83b1…` and `export = 18c34123d5ff84c8…`. The RFC reference, fed only the same `enc` and the X-Wing private key, computes exactly those bytes. The recorded values are `circl_ciphertext = cedef1e3…` and, for export, the audit's Python `py_exporter = fc7a1b15…`; `full_audit.py` stores no CIRCL export at all (the only CIRCL-side export-like field is `circl_exporter_secret`). CIRCL's HPKE is RFC-conformant on this vector; the recorded values are not its output.

Row 2's "128/128" is 96 full-field vectors plus 32 export-only vectors whose `key`/`base_nonce` are empty and are skipped by the reference; it is not stronger evidence than "96/96 full-field + 32/32 partial-field".

## 9. Files created/changed

Created (all outside the repository, under the execution root):

- `evidence/hpke/rfc9180.txt`, `rfc9180_excerpts.txt`, `rfc9380.txt`, `draft-connolly-cfrg-xwing-kem-11.txt`, `circl_vectors_rfc9180.json`
- `evidence/hpke/rfc9180_ref.py`, `corpus_check.py`, `crosscheck_cryptography.py`, `xwing_check.py`, `replay_recorded_hpke.py`, `circl_hpke_check.py`
- `evidence/hpke/{corpus_check.log, crosscheck_cryptography.log, xwing_check.json, replay_recorded_hpke.json, circl_hpke_check.json, oracle_components_cache.json, oracle_imports.txt, environment.txt, manifest.tsv, cleanup.txt}`
- `evidence/hpke/go_sources/{circl_hpke_main.go, circl_hpke_go.mod, xwing_direct_main.go}`
- `reports/hpke.md` (this file)

Changed in the repository: **none**. `git status --porcelain` is empty; there is no `reports/hpke.patch`.

Scratch cleanup (`evidence/hpke/cleanup.txt`): `R:\hpke-exec` (oracle rebuild + CIRCL HPKE helper + direct X-Wing probe), 12,276,798 bytes, deleted in the same session.

## 10. Test status

There is no repository test suite for this work. The executable checks are five runner scripts in `evidence/hpke`, each with a non-zero exit on failure — `corpus_check.py` (exit 0), `crosscheck_cryptography.py` (exit 0), `xwing_check.py` (exit 0), `replay_recorded_hpke.py` (exit 0), `circl_hpke_check.py` (exit 0) — plus `rfc9180_ref.py`, which is an importable reference module with no exit status of its own. No pre-existing repository tests were run or modified.

## 11. Verdict

**The HPKE half of `fnd-2026-0008` is invalid as RFC 9180 conformance evidence. The prior 10/10 is contaminated: it is differential agreement between two implementations of the same non-RFC key schedule, and its output was never produced by CIRCL's HPKE implementation.**

Specifically:

1. **Self-agreement, not conformance.** `oracle.go`'s `opHpkeBaseSetup` and `hpke_ref.py`'s `hpke_base_setup_sender` implement the same **12 deviations** from RFC 9180 §4/§5.1: the 11 structural rows of §7.2 plus the `Nh` length consequence of declaring KDF `0x0002` (48-byte `Nh`) while emitting a 32-byte `exporter_secret`. Every derived field differs from the RFC schedule on all 10 vectors (§7.3). "Self-agreement" here means two *independently written* implementations of one transcribed design (Go stdlib HMAC/AES vs Python `hmac`/`hashlib`/`cryptography` AES-GCM), not one program checking itself. The agreement is real; it measures fidelity to the custom design, not to RFC 9180.
2. **Mis-attribution.** `oracle.go` never imports `github.com/cloudflare/circl/hpke`; it uses CIRCL only for X-Wing (`dh/x25519`, `kem/mlkem/mlkem768`, vendored `kem/xwing`). CIRCL's actual HPKE, run on the same KEM inputs, produces the RFC 9180 output for vec-1 (`ct = 4dde6148…`, `export = 18c34123…`) and not the recorded values (`circl_ciphertext = cedef1e3…`; `fc7a1b15…` is the audit's Python `py_exporter`, and the audit records no `circl_export` field). The finding's phrase "match Cloudflare CIRCL v1.6.5 byte-for-byte" is false for the HPKE half. The audit JSON field names (`circl_key`, `circl_ciphertext`, …) contributed to this error: they label the stdlib oracle's output as CIRCL's.
3. **The review tested the wrong text.** `rev-2026-0008` did open an attack vector on the HKDF-Expand-Label structure, but it compared the Python framing against a TLS-presentation struct (`uint16 length; opaque label<7..255>; opaque info<0..2^16-1>`) that does not appear anywhere in RFC 9180, and concluded that it "matches RFC 9180 §5.1". Its counter-argument ("if the structure differed, the keys would differ on the first byte") is invalid when both sides share the defect. Independence of author is not independence of oracle.
4. **The X-Wing half is sound, with one anchor caveat.** `exp-2026-0023`'s subject matter — draft-11 §5.3 combiner, §5.2 key expansion, §5.5 decapsulation — is independently reproduced: 3/3 Appendix C KATs and 10/10 recorded vectors pass with pyca ML-KEM-768 + X25519 + SHA3-256, no CIRCL code. The 48-cell mutation matrix is consistent with the formula. Its residual limitation is that the encapsulation oracle is CIRCL (`EncapsulateDerand` with the recorded `eseed`), which is a CIRCL-versus-spec check, not an independent one; and the KAT anchor is draft-11 while the finding is scoped to draft-10 — the combiner formula is stable across those drafts, but draft-10 itself was not fetched to re-verify the vectors.
5. **Minimum required corrections to the record** (recommendation only; not applied here). The attribution is repeated outside `msn-2026-0009`, so the correction list is wider than the finding:

| Artifact | Current claim / location | Required correction |
|---|---|---|
| `fnd-2026-0008` | four HPKE bullets + "match Cloudflare CIRCL v1.6.5 byte-for-byte" (`statement`, lines 52–57); status `verified_conclusion`; 68-byte ciphertext (line 57) | Strike the four HPKE bullet lines and the "and HPKE Base mode wrapping" phrase; re-scope to the X-Wing KEM or mark the HPKE half `inconclusive`; correct 68→70 bytes. Its provenance cites the gitignored `.scratch/msn-2026-0009/full_audit.json` and `full_audit_summary.json` (lines 24, 26), whose `hpke_base_setup` block is the contaminated result. |
| `exp-2026-0024` | summary "per RFC 9180 §5.1"; `result.status: pass`; four wrong input lengths | **Keep `status: pass`** — it is true for the experiment's own cross-implementation equality predicate; add a `conformance`/`suite` field stating "custom construction, not RFC 9180". Fix the lengths (37/20/54/13 bytes; ciphertext 70). |
| `obs-2026-0032` | summary "per RFC 9180 §5.1"; note records the "1-byte label length, 2-byte info length" framing as verified | Strike the RFC attribution; record the framing as a deviation from RFC 9180 §4, not a verification of it. |
| `rev-2026-0008` | attack vector 2 "matches RFC 9180 §5.1"; verdict `SUPPORTS` | Withdraw attack vector 2 and the SUPPORTS verdict for the HPKE half: the adversarial pass tested a struct that is not in RFC 9180. |
| `vrf-2026-0009` | assertion 2: "Python HPKE Base mode (RFC 9180 5.1) is byte-exact conformant to CIRCL v1.6.5" (lines 51–52) | Re-runs the same harness, so it reproduces rather than validates; strike assertion 2. |
| `rpr-2026-0008` | classification "matches CIRCL v1.6.5 byte-exact on all 10 vectors" (line 75) | Same: the reproducer replays the harness; re-scope to the X-Wing half and note the HPKE harness defect. |
| `rpt-2026-0007` | summary "matches CIRCL v1.6.5 byte-exact on all 10 test vectors" | Correct the attribution; carry the 1,173-byte figure. |
| `rpt-2026-0008` | summary "byte-exact agreement between CIRCL v1.6.5 and a pure-Python reference implementation of … RFC 9180 Section 5.1" | Correct the attribution: the HPKE side is stdlib, not CIRCL. |
| `rpt-2026-0017` | lines 152–158 already record the five defects and the "tautology", but repeat 1,166 bytes and "Contained to .scratch; no committed artifact cites it" | Keep the finding; correct 1,166→1,173 for the actual inputs; correct the citation claim — the `.scratch` files are cited by `fnd-2026-0008:24,26`, `rpt-2026-0007:25,27`, `rpt-2026-0008:26`, `exp-2026-0023:66,68`, `exp-2026-0024:69` and `obs-2026-0030/31/32:15`. |
| `notes/msn-2026-0009.md:48` | correctly says the oracle "implements HPKE Base mode wrapping manually using stdlib `crypto/aes`, …" | No correction. Cite it as corroborating evidence: the synthesis contradicted the mission's own note. |
| `spc-2026-0002` | lines 41–46 describe RFC 9380 as "HPKE KEM Registry Update" / "Updates the IANA KEM registry" | False. RFC 9380 is "Hashing to Elliptic Curves" (IRTF, Informational; fetched 2026-11-25, 359,795 B, SHA-256 `A2E6AB02…`). Correct separately; it is the finding's cited source. |
| `spec-2026-10-03` §4.4 (process-finding) | substantively correct; 1,166 bytes; "corrupted gz"; "no committed artifact cites it" | 1,166→1,173 for the actual inputs; the gz is not corrupted (decompresses to 5,892,257 B; the listed hash is the gzip file's); the citation claim holds only for the `fnd-2026-0007` family. |

Provenance limitation for every replay-based correction: `full_audit.json`/`full_audit_summary.json` are gitignored `.scratch` files, and `fnd-2026-0008`'s `reproducer` field points at a gitignored path. A third party without `.scratch` can re-run the RFC reference (self-contained) but cannot re-derive the recorded values from the committed repository alone; `evidence/hpke/replay_recorded_hpke.json` preserves them.

Correct statement the evidence supports:

> CIRCL v1.6.5's HPKE Base mode (KEM 0x647A / KDF 0x0001 / AEAD 0x0001), given the audit's X-Wing keys and encapsulation seeds, produces output that matches an independent transcription of RFC 9180 §5.1 byte-for-byte on the 3 vectors tested (ciphertext and 32-byte export), and does not match the audit's recorded `circl_ciphertext`; for export the comparison is against the audit's Python `py_exporter`, because the audit records no CIRCL export. The recorded values come from a non-RFC key schedule implemented identically in `oracle.go` and `hpke_ref.py`.

## 12. Strongest counterargument, and why it fails

The independent review (`reviews/hpke-review.md` §21) formulated the strongest attack on this report: the decisive "0/10 / never CIRCL" result compares the record against a **Python transcription** of the recorded construction and a **rebuilt** oracle, not against the recorded binary. If the transcription were wrong the report would have refuted a straw man; if the rebuild were wrong the CIRCL comparison would be meaningless.

It fails on controls that were run and re-run:

- the transcription reproduces **all 10** recorded `key`, `base_nonce`, `exporter_secret`, `ciphertext` and the Python `export` — 10/10, so it is demonstrably the recorded construction;
- the rebuilt oracle reproduces **60/60** recorded values (`ss`, `enc` prefix, key, nonce, `exporter_secret`, ciphertext) on the same inputs, so the record is consistent with the source;
- CIRCL's `enc` equals the audit's KEM ciphertext on **3/3**, so the KEM inputs compared are identical and the only variable is the HPKE key schedule;
- the RFC reference is anchored **five ways**: A.1.1 read from the RFC text (10/10 checks), 128/128 CIRCL-bundled CFRG vectors, `cryptography` HPKE 32/32 two-way, CIRCL's own HPKE 3/3, and the reviewer's independent inline recomputation of every RFC field for vec-1.

A second, weaker counterargument — "the 10/10 is still a valid differential test of a custom construction" — is true but does not rescue the RFC 9180 claim, because `fnd-2026-0008` explicitly claims "RFC 9180 §5.1" and "match Cloudflare CIRCL v1.6.5 byte-for-byte". That distinction is the one this report draws.

## 13. Limitations and threats to validity

- Only the first 3 of 10 vectors were run through CIRCL's actual HPKE (all 10 were replayed through the recorded and RFC schedules). The 3 were selected in recorded order, not cherry-picked; the recorded schedule diverges on all 10.
- `cryptography` 50.0.1's HPKE API exposes no AAD parameter (`Suite.encrypt(plaintext, public_key, info=None)`), so all `cryptography` comparisons use empty AAD. This is a limitation of the API, not evidence about its conformance; the AAD-independent key schedule is what is compared.
- The oracle was rebuilt from the recorded source rather than re-running the recorded `oracle.exe`; the rebuild is validated by 60/60 recorded-value checks. A different Go toolchain (1.27.3 vs the recorded 1.26.4) was used; all values still matched exactly.
- The CIRCL HPKE helper uses the module-cache copy of `circl@v1.6.5` (upstream), while the audit used a vendored fork of `kem/xwing` with an added `Components` function. I verified the fork's `deriveKeyPair`/`combiner` bodies are line-identical to upstream; the KEM outputs matched the recorded values exactly, so the fork is not a confounder.
- RFC 9180 vectors come from the CIRCL-bundled copy of the RFC's corpus, cross-checked against the RFC text for A.1.1 only. The full 128-vector corpus was not re-transcribed from the RFC text.
- No claim is made about X-Wing's HPKE `DeriveKeyPair` (SHAKE256 pre-hash) as used by CIRCL's `genericNoAuthKEM`; it was outside the comparison because the audit supplied raw X-Wing keys.
- The corruption is an oracle defect, not a vulnerability; nothing here is embargoed.
- The reviewer re-ran all five checks independently and reproduced the results; its raw outputs are in `evidence/hpke-review/` and its report is `reviews/hpke-review.md`. Its dissent on one recommendation is adopted: `exp-2026-0024`'s `result.status: pass` is true for that experiment's own equality predicate and should not be changed; a `conformance` field should be added instead (§11 item 5).
- The reviewer's re-run did not re-fetch RFC 9180 (it verified the hash of the fetched copy) and did not fetch draft-10; the draft-11 anchor caveat in §11 item 4 applies to both.

## 14. Unresolved questions

- Whether `spc-2026-0002`'s RFC 9380 description ("HPKE KEM Registry Update") should be corrected separately. It is false — RFC 9380 is "Hashing to Elliptic Curves" (IRTF, Informational; verified 2026-11-25) — and it is the finding's cited source. It is outside the HPKE verdict but inside the finding's provenance; recommended as a separate specification correction.
- Whether `exp-2026-0023`'s encapsulation side should be re-anchored to the draft's `EncapsulateDerand` with the Appendix C `eseed` values (the KAT `ct` can be checked directly; the `eseed` split can be checked by re-deriving `ct_X` and `ct_M`, but ML-KEM `EncapsDerand` is not exposed by pyca 50.0.1, so `ct_M` cannot be recomputed without a second implementation).
- The reviewer resolved both questions this report previously left open: the downstream attribution is repeated in `rpt-2026-0007`, `rpt-2026-0008`, `rpr-2026-0008`, `vrf-2026-0009`, `exp-2026-0024`, `obs-2026-0032` and `notes/msn-2026-0009.md`; and `rpt-2026-0017` already records the five defects (lines 152–158) but repeats the 1,166-byte figure and the "no committed artifact cites it" claim. Both are now in the correction list in §11 item 5.

## 15. Reproduction instructions

```pwsh
cd C:\Users\Dhane\frontier-execution\2026-11-25\evidence\hpke
$env:PYTHONDONTWRITEBYTECODE="1"
$py = "C:\Users\Dhane\frontier\.venv\Scripts\python.exe"
& $py -B corpus_check.py              # expect n_reproduced 128, appendix_a11 all_pass true
& $py -B crosscheck_cryptography.py   # expect n_pass 32, rfc_a11 status PASS
& $py -B xwing_check.py               # expect 3/3 and 10/10 PASS (uses cached oracle components)
& $py -B replay_recorded_hpke.py      # now needs the oracle rebuild:
```

For `replay_recorded_hpke.py` and `circl_hpke_check.py`, rebuild the two Go helpers first (offline, from the archived sources; `oracle.go` is copied unmodified from `C:\Users\Dhane\frontier\.scratch\msn-2026-0009\oracle_src`):

```pwsh
# oracle
$dst = "R:\hpke-exec\oracle_src"; New-Item -ItemType Directory -Force $dst | Out-Null
Copy-Item -Recurse -Force C:\Users\Dhane\frontier\.scratch\msn-2026-0009\oracle_src\* $dst
cd $dst; $env:GOFLAGS="-mod=mod"; $env:GOPROXY="off"; $env:GOSUMDB="off"; go build -o oracle_rebuilt.exe .
# CIRCL HPKE helper
$dst2 = "R:\hpke-exec\circlhpke"; New-Item -ItemType Directory -Force $dst2 | Out-Null
Copy-Item C:\Users\Dhane\frontier-execution\2026-11-25\evidence\hpke\go_sources\circl_hpke_main.go $dst2\main.go
Copy-Item C:\Users\Dhane\frontier-execution\2026-11-25\evidence\hpke\go_sources\circl_hpke_go.mod $dst2\go.mod
Copy-Item R:\hpke-exec\oracle_src\go.sum $dst2\go.sum
cd $dst2; go build -o circl_hpke.exe .
```

Then re-run `replay_recorded_hpke.py` and `circl_hpke_check.py`. Delete `R:\hpke-exec` afterwards. The prerecorded outputs are `replay_recorded_hpke.json` and `circl_hpke_check.json`. The independent reviewer re-ran all five checks from this same directory and stored its own outputs in `evidence/hpke-review/` (`_review_corpus.json`, `_review_crosscheck.json`, `_review_xwing.json`, `_review_replay.json`, `_review_circl.json`).

## 16. Recommended next action

1. Correct the record as listed in §11 item 5 (strike the HPKE claims from `fnd-2026-0008`, add a `conformance: custom-construction` field to `exp-2026-0024` without changing `status: pass`, correct `obs-2026-0032`, withdraw `rev-2026-0008` attack vector 2, strike `vrf-2026-0009` assertion 2, and correct the attribution in `rpr-2026-0008`, `rpt-2026-0007`, `rpt-2026-0008` and `rpt-2026-0017`), preserving the X-Wing half.
2. If an RFC-conformant X-Wing-in-HPKE claim is wanted, publish the statement in §11 and add the 96/32/128 corpus reproduction as the reference-implementation argument — no new harness is needed.
3. If the X-Wing encapsulation path is to be anchored independently of CIRCL, add a KAT check against draft-11 Appendix C `ct` (feasible now) and record the ML-KEM `EncapsDerand` gap as the blocker for full derandomized encapsulation reproduction.
4. Correct `spc-2026-0002`'s RFC 9380 description in a separate specification correction; it is the cited source and misdescribes the document.
