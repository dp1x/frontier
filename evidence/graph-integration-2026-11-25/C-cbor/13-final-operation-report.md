# Final Operation Report — frontier-exec-2026-11-25

## Executive summary

This operation executed the Frontier research-to-engineering transition. It did not produce another portfolio; it produced code, experiments, tests, evidence, independent reviews, and corrected conclusions.

**Eleven missions delivered substantive results.** Four missions were not executed because the required local cohort is absent. Every delivered result went through an independent reviewer; every review returned **REVISE** with concrete corrections, and every correction was either repaired or explicitly scoped. The integration worktree passes the full non-adapter suite.

The strongest results are corrections:

1. **`fnd-2026-0008`'s HPKE half is invalid as RFC 9180 evidence.** The recorded 10/10 is agreement between two independent transcriptions of the same non-RFC key schedule; unmodified CIRCL HPKE produces different ciphertext and exporter output. The X-Wing combiner half survives.
2. **The FORMAL-208 model is a conservative superset.** A kernel-checked `okKey_all : ∀ k, okKey k (zeroEk k)` shows the model admits `k=5` and `k=0`; the formal gate also has a dead build-exit check.
3. **`frontier.execute`'s timeout was a lower bound.** A `timeout_s=1` call blocked 10.5–20.5 s when a descendant held the pipe, and detached grandchildren survived. The fix bounds the timeout and kills the tree; the credential/filesystem/network boundary remains open.
4. **CBOR canonical modes implement §4.2.3, not §4.2.1.** The historical corpus was structurally blind; ciborium also has a `canonical_len` defect for `[-256,-129]`.
5. **pycose 1.1.0 is RFC 9052 §3/§9 nonconformant** on duplicate labels: 10/13 duplicate-bearing fixtures are parsed/processed, 7/13 verify True. go-cose rejects 13/13.
6. **The mission-domain allowlist blocked five divisions.** It now accepts 11 domains.

## Parallelization statistics

| Metric | Actual |
|---|---|
| Delivering mission workers | **11** (INFRA, EXEC, X.509, CBOR, COSE, HPKE, TLS, WAL, ML-DSA, cross-ISA, CMS) |
| Orchestrator-led mission | 1 (SYN-01 FIPS 203) |
| Independent reviews | **12** (SYN-01, INFRA, EXEC, X.509, CBOR, COSE, HPKE, TLS, CMS, ML-DSA, cross-ISA, WAL) |
| Repair/report passes | **12** |
| Retries after HTTP 429 | **3** (ML-DSA, HPKE, cross-ISA) |
| Total subagent invocations | ~38 |
| Maximum observed concurrent mission workers | **11** plus reviews |
| Model concurrency limit | **20 requests** (observed 429) |
| Worktree isolation | 11 mission worktrees + integration + SYN-01 worktree |
| Commit/push | None |

The 20-request cap caused three initial 429 failures. Each was retried with a narrower prompt and completed. No agent was counted as successful unless it produced a report, evidence, and a reproducible command transcript.

## Infrastructure results

### INFRA-01 — Domain allowlist

`src/frontier/validate.py` and `localdocs/schemas/mission.schema.json` now accept 11 domains:
`cryptography`, `compilers`, `formal`, `interop`, `networking`, `operating-systems`,
`distributed-systems`, `security`, `protocols`, `systems`, `numeric-computing`.

Tests: pre-existing domains accepted, added domains accepted, invalid spellings rejected, schema/validator agreement, all 25 committed missions covered. The reviewer confirmed the domain blocker is genuinely removed. A non-string `domain` now returns a validation error instead of a `TypeError`.

### INFRA-02 — Duplicate-key gate

New `src/frontier/lint.py` detects duplicate mapping keys via `yaml.compose_all`, reporting file, dotted path, and lines. `tools/lint_artifacts.py`:
- default: exit 0, 19 known duplicates deferred by `tools/known_duplicate_keys.yaml` (10 files, occurrence counts pinned, no line numbers);
- `--strict`: exit 1 on all duplicates;
- missing/malformed baseline: exit 2, fail closed;
- a third occurrence at a pinned path: exit 1;
- keys compared by loader-resolved value, so `yes`/`true`, `1`/`0x1`, `~`/`null` are detected.

`msn-2026-0023`'s duplicate `terminal_reason: null` is removed; the real line-6 rationale is preserved. The 10 baselined files remain human adjudication debt; `msn-2026-0017` and `hyp-2026-0006` are the priority cases.

### EXEC — `frontier.execute`

Baseline (Windows 11 ARM64, Python 3.11.15 x64 emulated):

- `timeout_s=1` blocked **10.47 s** with an inherited pipe, **20.52 s** with a 20 s grandchild, and **10.45 s** with no timeout when the child exited immediately.
- Detached grandchildren survived and wrote beacons.
- `KUBECONFIG`, `NETRC`, `DOCKER_CONFIG`, `GIT_ASKPASS` leaked through the env filter.
- `~/.ssh/id_ed25519` (387 B) and `~/.docker/config.json` (403 B) were readable; filesystem and localhost network were unrestricted.

Fix: Job Object `KILL_ON_JOB_CLOSE`/`TerminateJobObject` (Windows), `start_new_session`/`killpg` (POSIX), temp-file capture instead of pipes, tree kill in `finally`, `RunResult.tree_kill`. Repaired tests: **11 passed**; the same tests against pre-fix code fail 5; disabling the kill path fails 3 containment tests. Full suite in the EXEC worktree: 247 passed. The docs now state the real boundary: env-name scrub + tree kill; filesystem, network, and credential files remain unrestricted.

## Mission matrix

| Mission | Executed | Implemented | Tests | Review | Integrated | Verdict |
|---|---|---|---|---|---|---|
| SYN-01 FIPS 203 model | Yes | Counterexample + CI guard | Lean 4.22; `okKey_all` | REVISE; corrected | Yes | **COUNTEREXAMPLE FOUND** |
| SYN-02 X.509 PathLen | Yes | Matrix + probes | 39 x509 tests | REVISE; corrected | Yes | **REPRODUCED** — keep candidate, no violation |
| SYN-03 ML-DSA | Yes | Go/pyca/OpenSSL harness | 150/150 cells; 10,356 flips | REVISE; corrected | Yes | **REPRODUCED** — bounded acceptance result |
| SYN-04 X-Wing/HPKE | Yes | Evidence correction | 128 RFC vectors; cryptography 32/32 | REVISE; corrected | Evidence only | **CORRECTED** — HPKE half invalid |
| SYN-05 QUIC/QPACK | No | — | — | — | — | **BLOCKED** — no cohort |
| SYN-06 TLS close-path | Yes | Loopback harness | 32/32 cells; 160 runs | REVISE; corrected | Yes | **DIVERGENT** — no receiver distinguishes both axes |
| SYN-07 canonical CBOR | Yes | Oracle + corpus | 26 tests; 18 vectors | REVISE; repaired | Yes | **CORRECTED** — §4.2.3 corpus-scoped |
| SYN-08 COSE duplicate labels | Yes | Raw-CBOR fixtures | 64 cells; 7/13 pycose verify | REVISE; corrected | Yes | **CONFIRMED** — pycose §3/§9 nonconformance |
| SYN-09 `frontier.execute` | Yes | Tree-kill fix | 11 tests; 247 full suite | REVISE; repaired | Yes | **IMPLEMENTED** |
| SYN-10 C11 atomics | No | — | — | — | — | **BLOCKED** — no compiler |
| SYN-11 Raft election | No | — | — | — | — | **DEFERRED** |
| SYN-12 SQLite WAL | Yes | VFS/process-kill harness | 26/26 cells; 0 missing keys | REVISE; repaired | Yes | **CONFIRMED** — process-kill only |
| SYN-13 IPv6 headers | No | — | — | — | — | **BLOCKED** — no cohort |
| SYN-14 CMS signedAttrs | Yes | DER fixture harness | 33 fixtures | REVISE; corrected | Yes | **DIVERGENT** — RSA preserves order, Ed25519 sorts |
| SYN-15 cross-ISA ML-KEM | Yes | Go/pyca/Rust harness | 95 independent comparisons, 0 mismatch | REVISE; repaired | Yes | **REPRODUCED** — reachable cohorts |
| INFRA-01/02 | Yes | Domain + lint + baseline | 57 tests | REVISE; repaired | Yes | **IMPLEMENTED** |

## Corrected prior conclusions

1. **`fnd-2026-0008` HPKE half invalid:** 0/10 fields match a correct RFC 9180 schedule; `oracle.go` does not import CIRCL HPKE; unmodified CIRCL gives different ct/export. X-Wing combiner survives 3/3 KATs.
2. **FORMAL-208 conservative superset:** `okKey_all` admits `k=5`; `EkTypeCheck := True`; the axiom transcript is not gated; `PIPESTATUS` guard was dead.
3. **X.509 `fnd-2026-0016`:** reproduced on 4/4 cores; anchor pathLen enforcement is RFC 5280 §6.2 behavior, not a violation; promotion assertion in `msn-2026-0022`/`vrf-2026-0018` is false.
4. **CBOR `fnd-2026-0013`:** historical corpus blind; canonical modes are §4.2.3; ciborium has a `[-256,-129]` `canonical_len` defect.
5. **`frontier.execute`:** timeout was a lower bound; descendants survived; env filter was not a credential boundary.
6. **SQLite WAL:** application-crash durability confirmed; power-loss/xSync untested.
7. **CMS:** OpenSSL RSA preserves received `signedAttrs` order; Ed25519 DER-sorts; duplicate `messageDigest` rejected; no violation claimed.
8. **COSE:** pycose 1.1.0 parses/processes duplicate labels and verifies 7/13; go-cose rejects 13/13; `a0` sub-claim withdrawn.
9. **Cross-ISA ML-KEM:** 95 independent comparisons, 0 mismatch; amd64 emulated, not native.
10. **ML-DSA:** 150/150 expected cells; no violation; bounded acceptance result, not a gate-by-gate proof.
11. **TLS close-path:** 32/32 cells; API divergence, not a TLS inability.

## Technical discoveries

- **Ciborium `canonical_len` defect:** negative integers in `[-256,-129]` are encoded as 3 bytes instead of 2, so canonical output is §4.2.1 order on `{-129,1000}`. This is a concrete upstream-reportable bug.
- **pycose duplicate-label acceptance:** `verify_signature()` returns True on raw duplicate bytes while the header collapses to the last value; `msg.phdr_encoded` still exposes the raw bytes, so an application-level check is possible.
- **CMS algorithm-dependent TBS:** RSA and Ed25519 reconstruct `signedAttrs` differently on non-DER input.
- **TLS API gap:** Python strict can detect truncation but not lost bytes; Go can distinguish boundary vs mid-record but not `close_notify` vs boundary truncation.
- **`frontier.execute` boundary:** env scrubbing is cosmetic against readable key files; the tree-kill fix is real but not a sandbox.
- **X.509 self-issued counting splits the cohort 2-2**, not uniformly H1.
- **CBOR `f8 14`–`f8 17`:** cbor-x and ciborium accept two-byte simple values that CBOR §3.3 declares not well-formed; cbor2 rejects them.

## Integration state

`wt/integration` on branch `exec/2026-11-25-integration`:
- 338 passed, 153 skipped, 4 deselected, 1 xfailed (full non-adapter suite).
- `ruff check src tests`: passes.
- `tools/lint_artifacts.py`: exit 0, 19 known duplicates deferred.
- `frontier.cli validate`: ok.
- All patches applied; no commits or pushes.

## Blockers

- **SYN-05:** no local QUIC/QPACK cohort.
- **SYN-10:** no gcc/clang/MSVC; native ARM64/x86-64 comparison required.
- **SYN-11:** deterministic multi-implementation Raft harness not built.
- **SYN-13:** no independent IPv6 parser cohort.
- **Power-loss/xSync:** APSW/VFS shim not available.
- **Native x86-64/Linux/AArch64 crypto extensions:** not tested.
- **ACVP/CAVP and a third ML-DSA code base:** not tested.
- **Graph promotion:** no mission/finding/observation artifacts were created; this requires a separate review-gated pass.
- **Schema enforcement:** still not in `frontier validate`; 16/25 missions reportedly fail `mission.schema.json`.

## Next operation

1. **Graph artifact pass:** create observations/reviews for the HPKE correction, CBOR repair, X.509 reproduction, COSE nonconformance, and EXEC containment; link with `supersedes`; keep promotion separate.
2. **Real confinement:** restricted token/AppContainer or namespaces+seccomp+cgroups for `frontier.execute`.
3. **Native architecture:** x86-64 native, Linux/ELF, AArch64 crypto extensions, ML-KEM-1024.
4. **SYN-05 cohort:** install two QUIC/QPACK parsers and run the unknown-frame MUST / 62-bit floor.
5. **SYN-11 harness:** deterministic Raft transport with etcd/raft and hashicorp/raft.
6. **SYN-10 toolchain:** add gcc/clang/MSVC and a native x86-64 runner.
7. **Schema enforcement:** add `jsonschema` validation to the validator with a migration allowlist.

## Artifacts

- Reports: `reports/*.md` (11 mission reports + SYN-01)
- Patches: `reports/*.patch`
- Evidence: `evidence/*` (vectors, logs, fixtures, certificates, Go/Rust sources)
- Reviews: `reviews/*.md`
- Worktrees: `wt/*`
- Integration: `wt/integration`
- Ledger: `03-task-ledger.md`
- Corrected claims: `10-corrected-claims.md`
- Blockers: `11-blockers-and-unexecuted-work.md`
- New opportunities: `12-new-opportunities.md`

## Repository safety

The canonical checkout remains at `f961b7d`, 0 ahead / 24 behind `origin/main`, with the pre-existing 86 status entries and an empty `git diff`. No commits, pushes, fetches, or merges were performed. All work is uncommitted in isolated worktrees.
