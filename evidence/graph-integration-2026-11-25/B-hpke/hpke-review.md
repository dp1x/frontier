# Independent review — HPKE / X-Wing re-anchoring (SYN-04)

**Reviewer:** independent reviewer, non-synthesizer role
**Date:** 2026-11-25
**Object:** `C:\Users\Dhane\frontier-execution\2026-11-25\reports\hpke.md`
**Worktree:** `C:\Users\Dhane\frontier-execution\2026-11-25\wt\hpke` @ `f961b7d`
(branch `exec/2026-11-25-hpke`); `git status --porcelain` empty before and after
**Mode:** read-only. No edits, commits, pushes, fetches, or merges. Reviewer scratch
(`R:\hpke-review`, `R:\hpke-exec`, 22,210,469 B) deleted in this session. Re-run
outputs in `evidence/hpke-review/`.

---

## 0. Verdict

**REVISE.**

The report's **conclusion is confirmed**: the HPKE half of `fnd-2026-0008` is
**invalid as RFC 9180 conformance evidence**. The recorded 10/10 is a real
differential agreement between two implementations of the same non-RFC key
schedule (`oracle.go` stdlib HPKE and `hpke_ref.py`), not CIRCL HPKE, and not
RFC 9180. Unmodified CIRCL HPKE, given the audit's KEM inputs, produces the RFC
output, not the recorded output. The X-Wing combiner half is separable and
survives: 3/3 draft-11 Appendix C KATs and 10/10 recorded vectors pass.

The report itself has twelve defects (E1–E12, §13), most editorial and one
material to the correction record (E5, the recorded export is Python-only).
None reverses the conclusion. Hence **REVISE**, not FAIL: the decisive evidence
is sound, reproduced, and correctly interpreted.

**Answer on `fnd-2026-0008`:** the HPKE half is **invalid as RFC 9180
evidence**, not "partially valid". The four HPKE bullets (key, base_nonce,
exporter_secret, ciphertext) are values of a non-RFC schedule; their 10/10
agreement is genuine as a *differential test of a custom construction*, but that
is not what the finding claims. The X-Wing bullets are separate and remain valid
subject to the disclosed encapsulation-oracle gap (§11).

---

## 1. Task

Attack the report's conclusion, not improve it:

1. Verify the RFC 9180 §5.1 key schedule from the fetched primary text and
   adjudicate every one of the alleged deviations.
2. Re-run the independent RFC reference and the comparison with the recorded
   `exp-2026-0024` vectors; confirm or refute 0/10 field equality and the
   128-vector / 96-supported claim.
3. Verify the CIRCL mis-attribution: does `oracle.go` use `circl/hpke`? Re-run
   unmodified CIRCL HPKE with the audit's inputs; confirm or refute the reported
   CIRCL ciphertext/export.
4. Check the X-Wing combiner half (3/3 KATs, 10/10 vectors) and its separability.
5. Hunt confounders and false positives/negatives.
6. Return PASS / REVISE / FAIL, state the status of `fnd-2026-0008`'s HPKE half,
   and preserve dissenting interpretations.

---

## 2. Files inspected

| Path | What I checked |
|---|---|
| `reports/hpke.md` | every claim, number, and citation below |
| `knowledge/experiments/exp-2026-0024.yaml` | design (suite_id, KSC, secret, key/nonce/export), `result.status`, annotated lengths |
| `knowledge/experiments/exp-2026-0023.yaml` | X-Wing-only design and 48-cell matrix; separability |
| `knowledge/findings/fnd-2026-0008.yaml` | statement, status, provenance, `68-byte` ciphertext claim |
| `knowledge/observations/obs-2026-0032.yaml` | recorded values, the TLS-style framing claim |
| `knowledge/reviews/rev-2026-0008.yaml` | attack vector 2 and its "RFC 9180 §5.1" assertion |
| `knowledge/verifications/vrf-2026-0009.yaml` | assertions 1–7, including the false "RFC 9180 §5.1" clause |
| `knowledge/reproducers/rpr-2026-0008.yaml` | "matches CIRCL v1.6.5" classification |
| `knowledge/reports/rpt-2026-0007.yaml`, `rpt-2026-0008.yaml`, `rpt-2026-0017.yaml` | downstream repetition of the attribution; 1,166-byte figure |
| `knowledge/process-findings/spec-2026-10-03/xwing-hpke-test-spec.md` | §4.4 five defects, 1,166-byte figure, "corrupted gz", citation claim |
| `knowledge/specifications/spc-2026-0002.yaml` | cited specification; RFC 9380 description |
| `knowledge/notes/msn-2026-0009.md` | mission note §2: "implements HPKE ... using stdlib crypto" |
| `C:\Users\Dhane\frontier\.scratch\msn-2026-0009\oracle_src\oracle.go` | imports, `opHpkeBaseSetup`, HKDF helpers |
| `...\oracle_src\xwing\xwing.go` vs `circl@v1.6.5\kem\xwing\xwing.go` | fork vs upstream combiner/deriveKeyPair |
| `...\.scratch\msn-2026-0009\hpke_ref.py`, `full_audit.py`, `full_audit.json` | recorded construction and inputs |
| `evidence/hpke/rfc9180_ref.py`, `corpus_check.py`, `crosscheck_cryptography.py`, `xwing_check.py`, `replay_recorded_hpke.py`, `circl_hpke_check.py` | the oracles and their controls |
| `circl@v1.6.5\hpke\{util.go,kembase.go,genericnoauthkem.go,vectors_test.go,algs.go}` | CIRCL's actual suite_id and key schedule; vector test |

Code integrity: the report's manifest hashes match the files I ran
(`rfc9180_ref.py 55222A5A…`, `corpus_check.py 05043BAE…`, `…`). The worktree is
clean.

---

## 3. Specification and source references

| Source | Bytes | SHA-256 | Check |
|---|---:|---|---|
| RFC 9180 text (`evidence/hpke/rfc9180.txt`) | 192,749 | `F45A8B7C…F1F8F6` | matches report |
| draft-connolly-cfrg-xwing-kem-11 | 61,105 | `1353F61F…DB786` | matches report |
| CIRCL corpus gz (`vectors_rfc9180_5f503c5.json.gz`) | 1,692,035 | `99195F41…A2310` | matches report |
| corpus decompressed (`circl_vectors_rfc9180.json`) | 5,892,257 | `61FC662F…EDE6` | matches report; I re-decompressed the gz and got this byte-for-byte |
| excerpts (`rfc9180_excerpts.txt`) | 7,481 | `D5DBD4DB…943D` | matches report |

Normative text, verified against the fetched RFC:

- §4, lines 355–362: `LabeledExtract(salt, label, ikm) = Extract(salt, "HPKE-v1" || suite_id || label || ikm)`;
  `LabeledExpand(prk, label, info, L) = Expand(prk, I2OSP(L,2) || "HPKE-v1" || suite_id || label || info, L)`.
  **No label-length prefix. No info-length prefix.**
- §5.1, lines 599–604: `suite_id = concat("HPKE", I2OSP(kem_id,2), I2OSP(kdf_id,2), I2OSP(aead_id,2))`.
- §5.1, lines 620–633: `psk_id_hash = LabeledExtract("", "psk_id_hash", psk_id)`;
  `info_hash = LabeledExtract("", "info_hash", info)`;
  `key_schedule_context = concat(mode, psk_id_hash, info_hash)`;
  `secret = LabeledExtract(shared_secret, "secret", psk)`;
  `key = LabeledExpand(secret, "key", ksc, Nk)`;
  `base_nonce = LabeledExpand(secret, "base_nonce", ksc, Nn)`;
  `exporter_secret = LabeledExpand(secret, "exp", ksc, Nh)`.
- §5.3, lines 865–866: `Export = LabeledExpand(exporter_secret, "sec", exporter_context, L)`.
- §5 Table 1, line 504: `mode_base = 0x00`.
- §7.2, lines 1108–1110: `0x0001 = HKDF-SHA256 (Nh=32)`, `0x0002 = HKDF-SHA384 (Nh=48)`.
- §7.3, lines 1185–1189: `0x0001 = AES-128-GCM (Nk=16, Nn=12, Nt=16)`.
- §7.1 Table 2, lines 1110–1126: DHKEM variants fix their own KDF; X25519 → SHA-256.

A.1.1 constants were verified *in the RFC text*, not only in the report's
transcription: `enc`, `shared_secret`, `key_schedule_context`, `secret`, `key`,
`base_nonce`, `exporter_secret` all appear at lines 2114–2129.

---

## 4. Hypothesis

- **H1 (report):** the recorded 10/10 is self-agreement on a non-RFC key
  schedule; the HPKE half of `fnd-2026-0008` is invalid; CIRCL HPKE was never
  executed; the X-Wing half survives.
- **H0 (competing, what I tried to establish):** the recorded 10/10 is genuine
  RFC 9180 conformance and/or genuine CIRCL output, and the report's comparison
  is a straw man produced by a wrong transcription or a wrong reference.

A verdict of FAIL for the report would require H0 to survive at least one of:
faithful transcription, correct reference, or genuine CIRCL attribution.

---

## 5. Method and exact commands

All Python with `PYTHONDONTWRITEBYTECODE=1`, from
`C:\Users\Dhane\frontier-execution\2026-11-25\evidence\hpke`.

```pwsh
Get-FileHash rfc9180.txt,draft-connolly-cfrg-xwing-kem-11.txt,circl_vectors_rfc9180.json,rfc9180_excerpts.txt -Algorithm SHA256
# re-decompress CIRCL's gz with System.IO.Compression.GZipStream and hash the bytes
C:\Users\Dhane\frontier\.venv\Scripts\python.exe -B corpus_check.py
C:\Users\Dhane\frontier\.venv\Scripts\python.exe -B crosscheck_cryptography.py
C:\Users\Dhane\frontier\.venv\Scripts\python.exe -B xwing_check.py
# rebuild the two Go helpers offline, from the archived sources:
go build -o oracle_rebuilt.exe .            # oracle_src, CIRCL v1.6.5 + vendored xwing fork
go build -o circl_hpke.exe .                # helper importing github.com/cloudflare/circl/hpke
C:\Users\Dhane\frontier\.venv\Scripts\python.exe -B replay_recorded_hpke.py
C:\Users\Dhane\frontier\.venv\Scripts\python.exe -B circl_hpke_check.py
# independent manual RFC schedule (inline, no import of rfc9180_ref.py) for vec-1
git -C C:\Users\Dhane\frontier-execution\2026-11-25\wt\hpke status --porcelain
```

The two Go helpers were built with `GOFLAGS=-mod=mod GOPROXY=off GOSUMDB=off`
(Go 1.27.3 windows/arm64) in reviewer scratch and copied to `R:\hpke-exec`, the
path the report's reproduction instructions use. Scratch deleted afterwards
(§20).

---

## 6. Actual outputs

| Run | Output |
|---|---|
| `corpus_check.py` | exit 0; `n_vectors 128`, `n_export_only 32`, `n_supported 96`, `n_reproduced 128`; `appendix_a11.all_pass true`; `by_mode` 32/32 in each of modes 0–3; `failures []` |
| `crosscheck_cryptography.py` | exit 0; `cryptography 50.0.1`, `n_vectors 32`, `n_pass 32`; A.1.1 key schedule decrypts under `cryptography` HPKE, status PASS |
| `xwing_check.py` | exit 0; `appendix_c` 3/3 PASS (seed 32, sk 32, pk 1216, eseed 64, ct 1120, ss 32); `recorded_vectors` 10/10 PASS |
| `replay_recorded_hpke.py` | exit 0; 10 vectors; 60/60 rebuild checks; 10/10 recorded construction reproduced; **0** fields matching RFC (`ksc`, `secret`, `key`, `base_nonce`, `exporter_secret`, `ciphertext`, `export`); **0** RFC opens of the recorded ciphertext |
| `circl_hpke_check.py` | exit 0; 3/3 rows: `circl_enc_equals_audit_enc=true`, `rfc_reproduces_circl_ct=true`, `rfc_reproduces_circl_export=true`, `circl_ct_equals_recorded_ct=false`, `circl_export_equals_recorded_export=false` |
| inline manual RFC schedule | all seven field checks `true`; `suite_id = 48504b45647a00010001` |
| `git status --porcelain` | empty; HEAD `f961b7d`; branch `exec/2026-11-25-hpke` |

vec-1 values (my re-run, matching the report):

| Field | Recorded construction | RFC 9180 |
|---|---|---|
| `suite_id` | `4b454d647a4b44460002414541440001` (16 B) | `48504b45647a00010001` (10 B) |
| `key_schedule_context` | 1,173 B | `0070cdec…2618da4e63` (65 B) |
| `secret` | `747540ae…bd983` | `1d8797e0…3b619` |
| `key` | `7092103d…b4` | `ee0e0b94…2e` |
| `base_nonce` | `419bff20…46` | `adab1e94…94` |
| `exporter_secret` | `f5067b3f…05f` | `5c43f342…c9a` |
| ciphertext | `cedef1e3…8a` (70 B) | `4dde6148…5d` (70 B) |
| export (Python) | `fc7a1b15…468` | `18c34123…e83` |

CIRCL HPKE, same inputs, vec-1:
`ct = 4dde6148e2ad83b1b4859e36e1ea441b8807002fed48051324220ed9f0c4c6bb8f22147e9c282cb0a6bbce696e51577f5f04b9c83ef22894f142b47dad4c4ab94dd81ae0a9d5`,
`export = 18c34123d5ff84c8832249892ae99066d64d872c4dcca85110c4ef6f67f88e83`.
Both are the RFC reference values, not the recorded values.

---

## 7. Results (per-cell)

| # | Cell | Reviewer status | Note |
|---|---|---|---|
| 1 | RFC reference vs A.1.1 (10 checks) | **PASS** 10/10 | values re-read from the RFC text |
| 2 | RFC reference vs CIRCL-bundled 128-vector corpus | **PASS** 128/128 | 96 full-field + 32 export-only partial-field |
| 3 | RFC reference vs `cryptography` HPKE, 32 two-way vectors | **PASS** 32/32 | X25519 and P-256 |
| 4 | A.1.1 accepted by `cryptography` HPKE | **PASS** | empty AAD (API limitation) |
| 5 | Oracle rebuild reproduces recorded audit | **PASS** 60/60 | ss, enc prefix, key, nonce, exporter_secret, ct |
| 6 | Recorded construction reproduced from recorded inputs | **PASS** 10/10 | key, nonce, exporter_secret, ct, export |
| 7 | Recorded construction vs RFC, per field | **DIVERGENT** 0/10 | all seven fields |
| 8 | RFC key opens recorded ciphertext | **FAIL** 0/10 | expected: different key |
| 9 | CIRCL `hpke` reproduces audit `enc` | **PASS** 3/3 | KEM inputs identical |
| 10 | RFC reference reproduces CIRCL ct/export | **PASS** 3/3 | source-verified `util.go` |
| 11 | CIRCL output equals recorded output | **FAIL** 0/3 | ct and export differ |
| 12 | Draft-11 Appendix C KATs | **PASS** 3/3 | pyca primitives only |
| 13 | Recorded X-Wing vectors | **PASS** 10/10 | pyca recomputation |
| 14 | `oracle.go` imports `circl/hpke` | **FAIL (does not)** | imports only `dh/x25519`, `mlkem/mlkem768`, local `xwing-oracle/xwing` |

---

## 8. Task 1 — every alleged deviation, against the primary text

The report's §7.2 table has **12 rows**, but row 12 ("Mode coverage: Base only /
Base only tested / correct scope") is not a deviation. The table therefore
substantiates **11** deviations. A genuine twelfth exists but is not tabulated:
for the declared KDF `0x0002` (HKDF-SHA384), `Nh = 48`, so a conforming
`exporter_secret` would be 48 bytes; the recorded one is 32. The report's
"12 deviations" is therefore numerically defensible only if that row is added;
as written, the table supports 11. This is a precision defect, not a substantive
one.

| # | RFC 9180 requirement (verified line) | Recorded construction (source) | Reviewer |
|---|---|---|---|
| 1 | `suite_id` starts `"HPKE"` (§5.1 599) | `"KEM"` (`oracle.go:226-230`, `hpke_ref.py:20-24`) | **CONFIRMED** |
| 2 | 10-byte `"HPKE"‖kem‖kdf‖aead` | 16-byte `"KEM"‖0x647A‖"KDF"‖0x0002‖"AEAD"‖0x0001` | **CONFIRMED** |
| 3 | `0x0001` = HKDF-SHA256 for SHA-256 (§7.2 1108) | declared `0x0002` = HKDF-SHA384, runs HMAC-SHA256 | **CONFIRMED** |
| 4 | `psk_id_hash = LabeledExtract("", "psk_id_hash", "")` = 32 B | `b""` (`oracle.go:233`) | **CONFIRMED** |
| 5 | `info_hash = LabeledExtract("", "info_hash", info)` = 32 B | absent | **CONFIRMED** |
| 6 | `mode` byte `0x00` prepended (§5 Table 1) | absent | **CONFIRMED** |
| 7 | `ksc = mode‖psk_id_hash‖info_hash` (65 B) | `enc‖suite_id‖b""‖info` (1,173 B) | **CONFIRMED** |
| 8 | `secret = LabeledExtract(shared_secret, "secret", psk)` | `Extract(zero_salt, shared_secret)` | **CONFIRMED** (salt/ikm swapped, no label) |
| 9 | `LabeledExpand = I2OSP(L,2)‖"HPKE-v1"‖suite_id‖label‖info` | adds 1-byte label length and 2-byte info length, omits suite_id | **CONFIRMED** |
| 10 | `exporter_secret = LabeledExpand(secret, "exp", ksc, Nh)` | `Extract(zero_salt, Expand-Label(secret,"exp",ksc,32))` | **CONFIRMED** (extra extract) |
| 11 | `Export = LabeledExpand(exporter_secret, "sec", ctx, L)` (§5.3) | label `"exp"` (`hpke_ref.py:96-97`) | **CONFIRMED** |
| 12 | `Nh = 48` for KDF `0x0002` (§7.2 1110) | `exporter_secret` 32 B | **CONFIRMED, not tabulated by the report** |
| — | Mode coverage Base only | Base only | correct scope, not a deviation |

No false positive: every one of the 11 tabulated rows is a real divergence from
the fetched text. No false negative in the substance: the only missing item is
the `Nh` length, which strengthens rather than weakens the conclusion.

One wording issue: the report calls the recorded framing "TLS-1.3-style". The
exact struct quoted by `rev-2026-0008` (`uint16 length; opaque label<7..255>;
opaque info<0..2^16-1>`) **is not in RFC 9180 at all** — I searched the fetched
text; the only `opaque label`/`opaque info` hit is `info_hash[Nh]`. The
implementation is a hybrid of the TLS presentation syntax and ad-hoc 1-/2-byte
lengths. The report's substantive claim (RFC 9180 has no label/info length
prefixes) is correct; the parenthetical provenance is loose.

---

## 9. Task 2 — 0/10 and 128/96

**0/10: confirmed (not refuted).** `replay_recorded_hpke.py` reports
`n_fields_matching_rfc = 0` for `key_schedule_context`, `secret`, `key`,
`base_nonce`, `exporter_secret`, `ciphertext`, and `export`, on all 10 vectors.
The per-vector diff counts match the report (KSC 1,172–1,173; secret 32; key 16;
nonce 11–12; exporter 31–32; ct 69–70; export 32). The recorded construction is
reproduced 10/10, so the comparison is not a straw man.

**128/96: confirmed.** The decompressed CIRCL corpus has 128 vectors, 32 with
`aead_id = 0xFFFF`, 96 supported; 128/128 reproduce. The corpus contains KEMs
16/18/32/33, KDFs 1/3, AEADs 1/2/3/FFFF, modes 0–3. The gz is **not corrupted**:
I decompressed it and got exactly 5,892,257 bytes with SHA-256 `61FC662F…EDE6`.
The report's correction of the process-finding's "corrupted gz" is right.

Caveat (not an error, because the report discloses it): the 32 export-only
vectors have empty `key`/`base_nonce` fields, and the reference skips those
fields, so "128/128" is not stronger evidence than "96/96 full-field + 32/32
partial-field". The report's parenthetical "96 supported + 32 export-only"
already states this.

---

## 10. Task 3 — CIRCL mis-attribution

**Confirmed.** `oracle.go` imports `crypto/aes`, `crypto/cipher`,
`crypto/hmac`, `crypto/sha256`, `circl/dh/x25519`, `circl/kem/mlkem/mlkem768`,
and the local `xwing-oracle/xwing`; it **does not import**
`github.com/cloudflare/circl/hpke`. `opHpkeBaseSetup` builds the key schedule
by hand with stdlib HMAC-SHA256 and AES-GCM (`oracle.go:207-272`).

Unmodified CIRCL HPKE (`hpke.NewSuite(hpke.KEM_XWING, hpke.KDF_HKDF_SHA256,
hpke.AEAD_AES128GCM)`, `sender.Setup(bytes.NewReader(eseed))`) on the audit's
X-Wing public key and 64-byte `eseed`:

| vec | CIRCL `enc` = audit `ct` | RFC ref reproduces CIRCL ct/export | CIRCL ct = recorded ct | CIRCL export = recorded `py_exporter` |
|---|---|---|---|---|
| 1 | true | true / true | false | false |
| 2 | true | true / true | false | false |
| 3 | true | true / true | false | false |

CIRCL's `util.go` implements exactly RFC 9180: `getSuiteID()` is
`'H','P','K','E'` + three big-endian uint16s; `keySchedule` computes
`pskIDHash`/`infoHash`, `ksc = modeID‖pskIDHash‖infoHash`,
`secret = labeledExtract(ss, "secret", psk)`, `exporterSecret = labeledExpand(secret,
"exp", ksc, ExtractSize())`; `labeledExpand` emits `I2OSP(L,2)‖"HPKE-v1"‖suiteID‖label‖info`.
CIRCL's own `vectors_test.go` runs the 128-vector CFRG corpus. So CIRCL's HPKE is
a conformant RFC 9180 implementation, and the recorded bytes are not its output.

**The precision defect in the report:** `circl_hpke_check.py` compares CIRCL's
export to `hpke[vid]["py_exporter"]`, and the audit has no `circl_export` field
at all (only `circl_exporter_secret`). The report's sentence in §11.2 — "CIRCL's
actual HPKE ... produces ... `export = 18c34123…` and not the recorded output
(`fc7a1b15…`)" — is true only if "recorded output" means "the recorded *Python*
export". A hostile reader can use this to claim the report compares CIRCL to a
value CIRCL never produced. The `ct` comparison is unaffected; the audit did
record a `circl_ciphertext`.

The mission note `knowledge/notes/msn-2026-0009.md` §2 independently corroborates
the report: "the audit's Go oracle implements HPKE Base mode wrapping manually
using stdlib `crypto/aes`, `crypto/hmac`, `crypto/sha256` directly". The
mis-attribution was a synthesis error, not an ambiguity in the code.

---

## 11. Task 4 — X-Wing half and separability

**Confirmed and separable.**

- **3/3 draft-11 Appendix C KATs PASS.** `expandDecapsulationKey(sk) =
  SHAKE256(sk, 96)` → `(sk_M, sk_X, pk_M, pk_X)`; `pk == pk_M‖pk_X`;
  `ss = SHA3-256(ss_M‖ss_X‖ct_X‖pk_X‖5c2e2f2f5e5c)` equals the published `ss`.
  KAT seed `7f9c2ba4…` is at draft-11 line 1132; field lengths are 32/32/1216/64/1120/32.
- **10/10 recorded vectors PASS.** pyca ML-KEM-768 decapsulates CIRCL's
  `ct_M`, pyca X25519 reproduces `ct_X` from `eseed[32:64]` and `ss_X`; the
  recomputed combiner output equals `circl_ss_xwing` for all 10.
- **Separability:** `exp-2026-0023` contains no HPKE; the combiner's inputs
  (`ss_M`, `ss_X`, `ct_X`, `pk_X`) are upstream of the HPKE key schedule, so the
  HPKE defect cannot corrupt the combiner result and vice versa. The only shared
  dependency is the harness/`full_audit.json`.
- **Residual gap:** the encapsulation path is CIRCL-only (pyca 50.0.1 exposes no
  ML-KEM `EncapsDerand`), so the 10/10 is decapsulation + combiner + X25519
  recomputation, not an independent derandomized encapsulation. The report
  states this in §11 item 4 and §13. The 3/3 KATs are the external anchor.

Version caveat: the KATs are draft-11, while the finding is scoped to draft-10.
`spc-2026-0002` records the vectors as bit-stable across -05/-08/-10/-11, but I
did not fetch draft-10 to re-verify that. The combiner formula is stable; the
claim "draft-10 §5.3" is supported indirectly, not by a draft-10 fetch.

---

## 12. Task 5 — confounders, false positives, false negatives

| Confounder | Check | Result |
|---|---|---|
| Vector transcription | Does the Python transcription reproduce the recorded outputs? | 10/10 key, nonce, exporter_secret, ct, export. A wrong transcription would not reproduce 10/10. |
| Key parsing | X-Wing pk = pk_M‖pk_X, sk = 32-byte seed; CIRCL `UnmarshalBinaryPublicKey(1216)` | KAT 3/3; pyca `from_seed_bytes(d‖z)`; `ct_X` from `eseed` checked |
| info handling | 37-byte info, same constant on both sides | Recorded puts `info` raw in KSC; RFC hashes it. The difference is a genuine deviation, not an input mismatch. |
| PSK handling | Base mode, no PSK | `psk = psk_id = ""` on both sides; no confounder |
| KDF choice | Recorded 0x0002 + SHA-256; RFC 0x0001 + SHA-256 | The hash is the same; the difference is the suite_id and label framing. No hash-mismatch confounder. |
| AES-GCM nonce | seq=0, `nonce = base_nonce XOR 0` on both sides | No nonce-handling deviation; the recorded nonce is wrong only because the key schedule is wrong. |
| Reference correctness | RFC A.1.1 + 128 CFRG vectors + `cryptography` 32/32 + CIRCL 3/3 + my inline manual computation | Five anchors; reference is correct |
| Recorded-vs-binary | Rebuilt oracle reproduces `ss`, `enc` prefix, key, nonce, exporter_secret, ct (60/60) | Record is consistent with source |
| Vendored fork | `combiner`/`deriveKeyPair` bodies semantically identical to upstream; `enc` matches audit | Not a confounder; only a SHA3 implementation swap (`x/crypto/sha3` vs `internal/sha3`) |
| Corpus provenance | gz decompressed and hashed | Byte-for-byte match; CFRG corpus per `vectors_test.go` |

**False positives:** none found in the deviation list. **False negatives:** the
report misses the `Nh` row (§8), the finding's 68-byte error (§13), and the
`spc-2026-0002` RFC 9380 error (§13).

A presentational caveat: the seven per-field failures are not independent. All
are downstream of the wrong suite_id/KSC; "0/10 on seven fields" is one
structural divergence observed seven ways, not 70 independent failures. The
report does not claim otherwise, but a reader could over-read it.

---

## 13. Defects in the report

| # | Defect | Evidence | Severity |
|---|---|---|---|
| E1 | "the same **12** deviations" is not supported by the §7.2 table: 12 rows, 11 deviations, 1 correct-scope row | §7.2, §11.1 | minor |
| E2 | "**Three** of the four annotated lengths in `exp-2026-0024` are wrong" — all four are wrong | exp lines 30–33: 32/18/52/14 vs measured 37/20/54/13 | minor |
| E3 | "ciphertext '68 bytes' (`exp-2026-0024`)" — the 68-byte claim is in `fnd-2026-0008:57`; `exp-2026-0024` has no ct size | fnd lines 56–57; exp design | minor (mis-citation) |
| E4 | "The review did not test this" — `rev-2026-0008` **did** open an attack vector on it; it tested it against a struct that is not in RFC 9180 and its defense is invalid | rev attack vector 2 | wording; substance correct |
| E5 | "recorded output (`…`, `fc7a1b15…`)" — that is `py_exporter`; the audit has no `circl_export` | full_audit.py:197–210 | **most exploitable** |
| E6 | "six scripts" — five runner scripts; there are six `.py` files, but `rfc9180_ref.py` is a module with no exit status | manifest; `rfc9180_ref.py` has no `main` | trivial |
| E7 | Correction list incomplete: `rpt-2026-0007`, `rpt-2026-0008`, `rpr-2026-0008`, `vrf-2026-0009`, `exp-2026-0024`, and `obs-2026-0032` repeat the attribution; `notes/msn-2026-0009.md` §2 carries the contradicting stdlib statement that should be cited as evidence; `rpt-2026-0017` repeats the 1,166 figure and the "no committed artifact cites it" claim | grep of knowledge/ | **material to the correction record** |
| E8 | Does not mention `spc-2026-0002`'s false "RFC 9380 = HPKE KEM Registry Update" description — the cited specification artifact is itself defective | spc-2026-0002 lines 42–47 | contributing cause |
| E9 | Does not state that `full_audit.json`/`full_audit_summary.json` are gitignored/transient, so the replay cannot be reproduced from the committed repo alone; the finding's `reproducer` field points to a gitignored path | fnd `reproducer`; artifact comments | provenance |
| E10 | Leaves `rpt-2026-0017` unresolved although it already records the defect and needs the same 1,166 correction | rpt-2026-0017 lines 155–157 | completeness |
| E11 | The "128/128" includes 32 partial-field export-only vectors; disclosed but the `n_reproduced` counter blurs it | corpus_check.py | presentational |
| E12 | "0/10 on any field" treats downstream fields as independent | replay summary | presentational |

None of E1–E12 changes the conclusion. E5 and E7 are the ones I would require
before the report is used as the durable correction record.

---

## 14. `fnd-2026-0008` HPKE half: status

**Invalid as RFC 9180 evidence.** Reasons:

1. The four HPKE bullets are outputs of `Extract(zero, ss)` + a TLS-style
   `HkdfLabel` construction with a 16-byte `"KEM"`-prefixed suite_id, not of RFC
   9180 §5.1. The RFC text at §4/§5.1 is unambiguous and does not contain the
   label/info length prefixes or the extra extract.
2. The finding's phrase "match Cloudflare CIRCL v1.6.5 byte-for-byte" is false
   for the HPKE half: `oracle.go` has no `circl/hpke` import, and unmodified
   CIRCL HPKE produces `4dde6148…`/`18c34123…` where the record has
   `cedef1e3…`/`fc7a1b15…`.
3. The independent review (`rev-2026-0008`) that was supposed to gate the
   promotion tested the wrong text and its counter-argument is invalid when both
   sides share the defect. `vrf-2026-0009` re-runs the same harness and therefore
   reproduces rather than validates it.

**Not "partially valid" as an RFC claim.** The 10/10 agreement is real, but it is
evidence that two transcriptions of a custom construction agree. That is a valid
statement about the custom construction and an invalid one about RFC 9180. The
distinction matters for the correction: do not strike the measurement as
fabricated; strike the *RFC 9180 and CIRCL* attribution.

The X-Wing bullets are separate and remain valid at the combiner/decapsulation
level. The finding's 68-byte ciphertext claim is internally wrong (measured 70),
independent of the RFC issue.

---

## 15. Dissenting interpretations (preserved)

1. **"The 10/10 is still a real differential test."** True, and the report says
   so. It is Go stdlib vs Python, two independently written implementations of
   the same transcribed design. It is not self-agreement in the sense of one
   program checking itself. The report's word "self-agreement" is defensible
   only with that qualification; it should not be read as "the same code ran
   twice".
2. **"`exp-2026-0024` passed its own design; do not demote `result.status`."**
   I dissent from the report's recommendation to "mark `result.status` as not
   RFC-conformant". `result.status: pass` is true for the experiment's own
   cross-implementation equality predicate. The correct repair is to add a
   `conformance`/`suite` field that says "custom construction, not RFC 9180",
   and leave `status: pass`. Conflating "the experiment failed" with "the
   experiment measured a non-RFC object" would lose information.
3. **"CIRCL is still in the stack."** The KEM is CIRCL-derived (`mlkem768`,
   `x25519`, vendored `xwing`), so "CIRCL" is not wholly absent from the audit.
   But the finding's phrase is "HPKE Base mode wrapping ... match Cloudflare
   CIRCL v1.6.5 byte-for-byte"; the HPKE part is stdlib. The partial defense
   does not rescue the claim.
4. **"The X-Wing half is contaminated by the same harness."** The harness is
   shared, but the 3/3 draft KATs and pyca decapsulation are external anchors;
   the HPKE defect is downstream and cannot change the combiner result. The
   encapsulation path remains the disclosed gap.
5. **"`rev-2026-0008` was independent."** It was a separate role, but its HPKE
   attack vector cites a struct that is not in RFC 9180. Independence of author
   is not independence of oracle. The report's "the review did not test this" is
   too strong; the accurate statement is "the review tested the wrong text".

---

## 16. Limitations of this review

- I did not re-fetch RFC 9180 from the network; I used the report's fetched copy
  and verified its SHA-256. The text is self-consistent with the known RFC 9180
  §4/§5.1 content and with CIRCL's source.
- I did not fetch draft-10; the X-Wing KAT anchor is draft-11. `spc-2026-0002`
  says the vectors are bit-stable across drafts, but that is the repo's claim,
  not my measurement.
- I re-ran the CIRCL HPKE check on 3 of 10 vectors only, as the report did. The
  10/10 replay and the source inspection of `util.go` make the provenance
  conclusion robust; the 3/3 is a disambiguation, not a conformance matrix.
- The `cryptography` HPKE API has no AAD parameter, so the 32-vector cross-check
  uses empty AAD. The key schedule is AAD-independent, so this is adequate.
- The full recorded vectors live only in gitignored `.scratch`; my re-run used
  `full_audit.json` and the evidence `replay_recorded_hpke.json` preserves the
  values. A third party without `.scratch` cannot re-run the replay from the
  committed repo alone.
- I did not run the repository test suite; it is not relevant to this work.
  I did not run `frontier validate`.

---

## 17. Unresolved questions (and what I resolved)

The report left two open:

- **"Whether any downstream artifact outside `msn-2026-0009` repeats the 'CIRCL
  HPKE' attribution."** **Resolved: yes.** `rpt-2026-0007` (summary: "matches
  CIRCL v1.6.5 byte-exact"), `rpt-2026-0008:202`, `rpr-2026-0008:75`,
  `vrf-2026-0009` assertion 2, `exp-2026-0024` summary, `obs-2026-0032` summary,
  and `notes/msn-2026-0009.md` §2 (which correctly says stdlib, contradicting
  the finding). `obs-2026-0027`/`obs-2026-0029` concern the *real* CIRCL HPKE
  from `msn-2026-0008` and are not part of this defect.
- **"Whether `rpt-2026-0017` already records the same defect."** **Resolved:
  yes.** `rpt-2026-0017` lines 155–157 record the five defects and the
  tautology, but repeat the 1,166-byte figure and the "no committed artifact
  cites it" claim. It should be in the correction list.

New unresolved: whether `spc-2026-0002`'s RFC 9380 description ("HPKE KEM
Registry Update") should be corrected separately. It is false — RFC 9380 is
"Hashing to Elliptic Curves" and does not update an HPKE KEM registry. That is
outside the HPKE verdict but inside the finding's provenance.

---

## 18. Reproduction instructions

```pwsh
cd C:\Users\Dhane\frontier-execution\2026-11-25\evidence\hpke
$env:PYTHONDONTWRITEBYTECODE="1"
$py = "C:\Users\Dhane\frontier\.venv\Scripts\python.exe"
& $py -B corpus_check.py              # expect 128/128, 96 supported, A.1.1 all_pass
& $py -B crosscheck_cryptography.py   # expect 32/32
& $py -B xwing_check.py               # expect 3/3 and 10/10
# rebuild Go helpers offline; staged at R:\hpke-exec as in the report
& $py -B replay_recorded_hpke.py      # expect 0/10 RFC match, 10/10 reproduced
& $py -B circl_hpke_check.py          # expect CIRCL ct/export != recorded
```

Reviewer outputs are in `evidence/hpke-review/` (`_review_corpus.json`,
`_review_crosscheck.json`, `_review_xwing.json`, `_review_replay.json`,
`_review_circl.json`). The Go helpers were deleted; rebuild from
`evidence/hpke/go_sources/` and `.scratch/msn-2026-0009/oracle_src/`.

---

## 19. Recommended next action

1. **Accept the report's conclusion** with the corrections in §13. In
   particular: change "12 deviations" to "11 tabulated + 1 unlisted `Nh`
   deviation"; change "three of the four" to "all four"; change "recorded
   output" to "recorded Python `py_exporter`" in the CIRCL paragraph; add the
   downstream attribution list and `rpt-2026-0017` to the correction list.
2. **Correct the record:** strike the four HPKE bullets and the "CIRCL
   byte-for-byte" phrase from `fnd-2026-0008`; demote/re-scope; correct
   `obs-2026-0032`, `exp-2026-0024`, `rev-2026-0008`, `vrf-2026-0009`,
   `rpr-2026-0008`, `rpt-2026-0007`, `rpt-2026-0008`, `rpt-2026-0017`, and
   `notes/msn-2026-0009.md` as applicable. Do not rewrite history.
3. **Keep the X-Wing half.** Add the 3/3 Appendix C KATs as the external
   anchor; record the ML-KEM `EncapsDerand` gap as the residual blocker.
4. **Correct `spc-2026-0002`'s RFC 9380 description** in a separate
   specification correction; it is the cited source and it misdescribes the
   document.

---

## 20. Files created/changed

Created (outside the worktree):

- `reviews/hpke-review.md` (this file)
- `evidence/hpke-review/_review_corpus.json`, `_review_crosscheck.json`,
  `_review_xwing.json`, `_review_replay.json`, `_review_circl.json`,
  `_review_replay.err`, `_review_circl.err`

Changed in the repository: **none**. `git status --porcelain` in the worktree
is empty before and after this review; there is no commit, patch, or fetch.

Scratch cleanup: `R:\hpke-review` + `R:\hpke-exec` = 22,210,469 B deleted in
this session; `Test-Path` false for both. The rebuilt `oracle_rebuilt.exe` and
`circl_hpke.exe` were used only for the re-runs above and were not promoted.

---

## 21. Strongest counterargument (and why it fails)

The strongest attack on the report is that its decisive "0/10 / never CIRCL"
result is a comparison against a **Python transcription** of the recorded
construction and a **rebuilt** oracle, not against the recorded binary. If the
transcription were wrong, the report would have refuted a straw man; if the
rebuild were wrong, the CIRCL comparison would be meaningless.

It fails on the report's own controls, which I re-ran:

- the transcription reproduces all 10 recorded `key`, `base_nonce`,
  `exporter_secret`, `ciphertext` and the Python `export` — 10/10;
- the rebuilt oracle reproduces 60/60 recorded values (`ss`, `enc` prefix, key,
  nonce, exporter_secret, ct) on the same inputs;
- CIRCL's `enc` equals the audit's KEM `ct` on 3/3, so the KEM inputs are
  identical;
- the RFC reference is anchored four ways (A.1.1 from the RFC text, 128 CFRG
  vectors, `cryptography` HPKE 32/32, CIRCL 3/3), and my independent inline
  computation reproduced every RFC field for vec-1.

A second, weaker counterargument — "the 10/10 is still a valid differential
test of a custom construction" — is true but does not rescue the RFC 9180
claim, because the finding explicitly claims RFC 9180 §5.1 and CIRCL
byte-for-byte agreement. That is the precise distinction the report draws, and
it is correct.
