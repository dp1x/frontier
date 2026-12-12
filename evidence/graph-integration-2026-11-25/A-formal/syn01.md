# SYN-01 — FIPS 203 parameter-domain counterexample

**Mission:** Does the existing `EkCheck` model establish the FIPS 203 §7.2 parameter/byte constraints, or does its formal domain admit invalid parameter values such as `k = 5`?

**Status:** **COUNTEREXAMPLE FOUND (extracted model, kernel-checked).**
**Reviewer:** independent formal review, 2026-11-25 — **REVISE**; the core proof is confirmed, the report is corrected below. Review: `reviews/syn01-review.md`.
**Worktree:** `wt\syn01` (branch `exec/2026-11-25-syn01`)
**Patch:** `reports\syn01.patch`
**Evidence:** `evidence\syn01\EkParamCounterexample.lean`, `evidence\syn01\lean_check.txt`

## 1. Files inspected

- `formal/Formal/EkCheck.lean` — `Ek`, `ekBytes`, `EkTypeCheck`, `eq7_1`, `okKey`, `okKey_iff_eq7_1`.
- `formal/Formal/ByteEncode.lean` — `bit`, `gbit`, `wsum`, `seg`, `dec`, `encByte`.
- `formal/axioms.txt` — committed axiom transcript.
- `.github/workflows/formal.yml` — build and transcript steps.
- `.gitignore` — Lean/lake exclusions.
- `knowledge/verifications/vrf-2026-0017.yaml` — FORMAL-208 verification record.
- `formal/lean-toolchain` — `leanprover/lean4:v4.22.0`.

## 2. Normative source and exact model claim

`formal/Formal/EkCheck.lean` quotes FIPS 203 §7.2 step 1:

> “1. (Type check) If ek is not an array of bytes of length 384k + 32 for the value of k specified by the relevant parameter set, then input checking failed.”

The model defines:

```lean
abbrev Ek (k : Nat) := Fin (384 * k + 32) → Nat
def EkTypeCheck (k : Nat) (ek : Ek k) : Prop := True
def okKey (k : Nat) (ek : Ek k) : Prop :=
  EkTypeCheck k ek ∧ (∀ y, ekBytes k ek y < 256) ∧ eq7_1 k ek
```

`k` is an unconstrained `Nat`. `EkTypeCheck` is the constant `True`. The only length constraint is carried by the `Fin (384*k+32)` index, so `Ek 5` is a well-formed type with 1,952 bytes.

## 3. Hypothesis

- H1: the model is parameter-faithful; instantiating `k = 2,3,4` yields the specification check, and `k = 5` is not admissible.
- H2: the model is a conservative superset; `k = 5` is admissible and `okKey 5 (fun _ => 0)` is inhabited.

## 4. Method

`EkCheck.lean` imports `Mathlib.Tactic`, `Formal.ByteEncode`, and `Formal.LengthCheck`. Mathlib is not present locally, and building/downloading it is prohibited by the repository's compute policy. I therefore extracted the exact definitions into a standalone Lean 4.22 file with one deliberate substitution:

- `wsum` is defined as the recursively summed finite series instead of `Finset.sum` over `Finset.range`. For finite `N`, the two definitions are semantically identical; the substitution avoids Mathlib.

The extracted file preserves `bit`, `gbit`, `seg`, `dec`, `encByte`, `ekBytes`, `EkTypeCheck`, `eq7_1`, and `okKey`. It defines `zeroEk k := fun _ => 0` and proves `okKey 5 (zeroEk 5)`.

## 5. Commands and actual output

```powershell
elan run leanprover/lean4:v4.22.0 lean `
  C:\Users\Dhane\frontier-execution\2026-11-25\evidence\syn01\EkParamCounterexample.lean
```

Output (after warnings about unused simp arguments):

```text
okKey_five : okKey 5 (zeroEk 5)
'okKey_five' depends on axioms: [propext, Quot.sound]
```

There is no `sorryAx`, no `Classical.choice`, and no `native_decide` axiom. The proof is a kernel-checked inhabitant of `okKey 5`.

## 6. Result

**H2 is confirmed for the extracted model, and the result is broader than `k = 5`.** The kernel-checked theorem is:

```lean
theorem okKey_all (k : Nat) : okKey k (zeroEk k)
```

`k = 5` is a corollary (`okKey_five := okKey_all 5`), not a special case. The model admits every `Nat`, including `0` and `5`.

- `Ek 5` has `384*5+32 = 1952` bytes; the approved ML-KEM parameter sets are ML-KEM-512/768/1024 with ek lengths 800/1184/1568.
- `EkTypeCheck 5 (zeroEk 5)` holds because the definition is `True`.
- `okKey 5 (zeroEk 5)` holds because the zero key passes the byte bound and the per-index `eq7_1` predicate.

This is a **signature-level gap**: `k : Nat` and `EkTypeCheck := True`. It is not evidence that the byte/bit model misstates FIPS 203 for the approved parameter sets. The same gap is recorded in prose in `vrf-2026-0017`; the counterexample makes it executable.

## 7. Formal-gate verification

The formal gate is weaker than “kernel-accepted” suggests:

- `formal/axioms.txt` lists seven theorems. Six depend on `[propext, Classical.choice, Quot.sound]`; `step1_length_injective` depends on `[propext, Quot.sound]`.
- `.github/workflows/formal.yml` regenerates `axioms.txt` into the workspace and uploads it as an artifact, but never diffs it against the committed file. A changed axiom inventory would leave the job green.
- **The build-exit guard is dead.** The workflow runs `lake build ... | tee build.log`, then `echo "BUILD_EXIT=${PIPESTATUS[0]}"`, then `test ${PIPESTATUS[0]} -eq 0`. The `echo` resets `PIPESTATUS`, so the `test` sees the echo's status. A failing build would print `BUILD_EXIT=1` and the step would still pass. The reviewer reproduced this locally. The patch captures the exit status before the echo.
- The workflow runs `lake update`; `.gitignore` excludes `formal/lake-manifest.json`, so the dependency closure is unpinned. The elan installer is fetched and executed unpinned.
- `vrf-2026-0017` is schema-incomplete: it lacks the required `result` and `environment` fields, has no Lean command, and uses `status: current`, which is not a verification status. It asserts an outcome without a reproducible transcript.
- `formal/ekcheck_arith_probe.lean` is not built by the workflow.

These are recorded as observations, not as proof that the committed transcript is wrong. The transcript itself is internally consistent.

## 8. Files changed

In `wt\syn01` (uncommitted):

- **Added** `formal/Formal/EkParamCounterexample.lean` — a standalone, Mathlib-free counterexample guard that proves `okKey_all` and `okKey 5`. It is a frozen copy, so it documents the gap; it does not detect a future repair to `EkCheck.lean`.
- **Modified** `.github/workflows/formal.yml` — added a step that runs the counterexample with the pinned Lean toolchain before generating the axiom transcript, and fixed the dead `PIPESTATUS` build-exit guard.

The canonical checkout was not touched.

## 9. Test status

| Check | Status |
|---|---|
| Standalone Lean 4.22 check | **PASS** |
| Independent reviewer re-run | **PASS** — `okKey_all` and `okKey_five` both have axioms `[propext, Quot.sound]`; no `sorryAx`, no `native_decide`, no `Classical.choice` |
| Axiom inventory of `okKey_all` / `okKey_five` | `[propext, Quot.sound]` |
| Original `lake build` with Mathlib | **NOT RUN** — Mathlib is not local; downloading/building it violates the compute policy |
| CI workflow run | **NOT RUN** — no push authorization |
| Regression test for the counterexample | Added to `formal.yml`, not executed here |

## 10. Limitations and threats to validity

1. The proof is about an **extraction**, not the original `EkCheck.lean` build. The extraction preserves the definitions but replaces `Finset` summation with a recursive sum.
2. The original file imports Mathlib; its `okKey` may have additional typeclass/coercion behavior not visible in the extraction. The source text shows the same definitions, but the original build was not run.
3. The counterexample shows the model admits `k=5`; it does not show the model is unsound for `k=2,3,4`. The model may still prove the intended proposition for the valid parameter sets.
4. The `okKey` model is a conjunction; `EkTypeCheck := True` is the load-bearing gap. A parameter-admissibility predicate is the missing piece.
5. The formal gate observations are source-level; no CI run was performed.
6. `okKey_all` holds for every `Nat`, so the counterexample is a fact about the model signature (`k : Nat`, `EkTypeCheck := True`), not evidence that the byte/bit model misstates FIPS 203 for the approved parameter sets. The reviewer’s stronger refutation attempt (`okKey_all` with a constant-zero `wsum`) confirms the result has no arithmetic content.
7. The added CI step is a frozen counterexample guard. It cannot detect a repair to `EkCheck.lean`; a real repair needs a parameter-admissibility theorem and a CI diff of the axiom transcript.

## 11. Unresolved questions

- Does `okKey 5` remain inhabited in the original Mathlib build? The source definitions say yes; a CI run would settle it.
- Should the fix be a `ParamSet` inductive (`k512 | k768 | k1024`) with a `k` projection, or a `k ∈ {2,3,4}` predicate with a bridge to `MLKEMParam`?
- Should `EkTypeCheck` remain `True` with a separate `Admissible k` hypothesis, or become `Admissible k ∧ ...`?
- Which existing theorems must be restated if `k` is constrained? `step1_length_injective`, `step1_pairwise_distinct`, `okKey_iff_eq7_1`, and the accept/reject pair all quantify over `k`.

## 12. Reproduction

```powershell
$op='C:\Users\Dhane\frontier-execution\2026-11-25'
elan run leanprover/lean4:v4.22.0 lean "$op\evidence\syn01\EkParamCounterexample.lean"
git -C "$op\wt\syn01" diff --stat
```

## 13. Recommended next action

Add a parameter-admissibility layer, not a wholesale rewrite:

```lean
inductive ParamSet | k512 | k768 | k1024
def ParamSet.k : ParamSet → Nat
  | k512 => 2 | k768 => 3 | k1024 => 4

def Admissible (k : Nat) : Prop := k = 2 ∨ k = 3 ∨ k = 4

theorem not_admissible_five : ¬ Admissible 5 := by decide
```

Then either:
- state the §7.2 theorem with `(hk : Admissible k)` and prove the reject direction for `k=5`; or
- index `Ek` by `ParamSet` and define `EkPS : ParamSet → Type := fun p => Fin (384 * p.k + 32) → Nat`.

Run the original `lake build` in CI, diff `axioms.txt`, and add the counterexample step. Promote only after an independent formal review.
