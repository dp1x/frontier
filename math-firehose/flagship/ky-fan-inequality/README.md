# Ky Fan's inequality (1950) and Wang–Wang's lower bound (1984) with equality cases

Flagship Lean project certifying the locked Challenge statement for Ky Fan's inequality (1950) and Wang–Wang's lower bound (1984) with equality cases
(`ky_fan_wang_wang`) with Lean 4.36.0 / Mathlib v4.36.0 on GitHub Actions
`ubuntu-latest`. Verification is CI-only under repository policy; no local Lean
compilation is evidence.

## Locked challenge (`Challenge.lean`)

```lean
import Mathlib

/-- Arithmetic mean on `Fin n`. -/
noncomputable def kfA {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, x i) / (n : ℝ)

/-- Geometric mean on `Fin n`. -/
noncomputable def kfG {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∏ i : Fin n, x i) ^ ((n : ℝ)⁻¹)

/-- Harmonic mean on `Fin n`. -/
noncomputable def kfH {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (n : ℝ) / ∑ i : Fin n, (x i)⁻¹

/-- **Ky Fan's inequality (1950) and Wang–Wang's lower bound (1984)** with exact equality
    characterizations: for `n ≥ 1` and `xᵢ ∈ (0, 1/2]`,
    `H(x)/H(1-x) ≤ G(x)/G(1-x) ≤ A(x)/A(1-x)`,
    with equality on either side iff all `xᵢ` are equal. -/
theorem ky_fan_wang_wang {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i : Fin n, 0 < x i ∧ x i ≤ 1 / 2) :
    let y : Fin n → ℝ := fun i => 1 - x i
    (kfG x / kfG y ≤ kfA x / kfA y) ∧
    (kfG x / kfG y = kfA x / kfA y ↔ ∀ i j : Fin n, x i = x j) ∧
    (kfH x / kfH y ≤ kfG x / kfG y) ∧
    (kfH x / kfH y = kfG x / kfG y ↔ ∀ i j : Fin n, x i = x j) := by
  sorry
```

## Proof architecture

All Solution modules are at most 220 lines (zero `sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, or
`decide := true`; no deprecated `if_pos`/`if_neg`/`if_true`/`if_false`/`push_neg` or `simp` over `@[simps]`):

- `Solution/KyFan/Helpers.lean` (53 lines): restates root `kfA`, `kfG`, `kfH` and proves `kfA_one_sub`, positivity of `kfG`/`kfA`, `kfG_div`, and `kfG_const` (geometric mean of a positive constant).
- `Solution/KyFan/Algebra.lean` (84 lines): proves the ratio algebra lemmas `ratio_eq_inv_iff`, `div_le_inv_of_mul_le`, `div_div_same_num`, and `ratio_all_eq_iff` (constant ratios iff equal entries, using cross-multiplication).
- `Solution/KyFan/Deriv.lean` (190 lines): defines the one-dimensional auxiliary functions `g1` and `g2`; proves their derivative formulas and factorized signs (`hasDerivAt_g1_factor`, `hasDerivAt_g2_factor`), `g1_self`/`g2_self`, and the strict-minimum helper lemmas `strict_min_of_deriv_Ioc` and `strict_min_of_deriv_Ici` via `strictAntiOn_of_deriv_neg`/`strictMonoOn_of_deriv_pos` on `Icc` intervals.
- `Solution/KyFan/Upper.lean` (200 lines): proves `ky_fan_upper`: `kfG x / kfG y ≤ kfA x / kfA y` and equality iff all `xᵢ` are equal, using the tangent-majorant `g1` on `Ioc 0 (1/2)`, the identity `∑ g1(a, xᵢ) = n log(a/(1-a)) - (∑ log xᵢ - ∑ log(1-xᵢ))`, and `Real.log_le_log_iff`.
- `Solution/KyFan/LowerLe.lean` (171 lines): proves the lower inequality `kfH x / kfH y ≤ kfG x / kfG y` with `sᵢ = (1-xᵢ)/xᵢ`, `c = kfG s ≥ 1`, `tᵢ = sᵢ/c`, and the majorant `g2(c, tᵢ) ≥ 0` summed to `(∑ xᵢ⁻¹) - c (∑ (1-xᵢ)⁻¹) ≥ 0`.
- `Solution/KyFan/LowerEq.lean` (207 lines): proves the exact lower-bound equality characterization by showing `∑ g2(c, tᵢ) = 0 ↔ ∀ i, tᵢ = 1 ↔ ∀ i, sᵢ = c ↔ ∀ i j, xᵢ = xⱼ`.
- `Solution/KyFan/Main.lean` (20 lines): assembles the upper inequality/equality and lower inequality/equality into `ky_fan_wang_wang_aux`.
- `Solution.lean` (14 lines): root-namespace wrapper matching `Challenge.lean`.

The theorem is the locked Challenge statement `ky_fan_wang_wang`; helper definitions `kfA`, `kfG`, `kfH` are restated verbatim in `Solution/KyFan/Helpers.lean` because the Solution cannot import `Challenge`. The proof is classical.

## CI certification

Run <https://github.com/dp1x/frontier/actions/runs/52173070302> certifies commit
`e3401678e10d7a7256ba5f09346c1e99bb97d8d6` on `feat/math-firehose`:

- lake build jobs: 18,268 (build log)
- comparator Solution build jobs: 18,265 (comparator log)
- lean4lean checked declarations: 27,525
- con-leche accepted declarations: 27,524
- con-ron accepted declarations: 27,524
- build log warning lines: 10
- comparator log warning lines: 10
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- all six kernels accept: Lean paranoid, `lean4lean`, `nanoda`, `con-leche`
  (`--verified`), `con-ron` (`--verified`), and Lean default;
- no `sorryAx` or introduced axioms; warning lines are module-system notices
  for the umbrella `Mathlib` imports (`Challenge.lean`, the Solution modules,
  `Solution.lean`), the intentional `Challenge.lean` `sorry` declaration, and
  any linter style or unused-variable notice (build/comparator logs each have
  10 and 10 warning lines respectively; no
  proof-logic warnings or deprecated-lemma warnings).

## Reproducing

Local Lean/Lake compilation is intentionally not run in this workspace.
Trigger CI with:

```bash
gh workflow run flagship-ky-fan-inequality.yml --ref feat/math-firehose -f expect=accept
```

The reject-sorry smoke test is dispatch 52169968329 (<https://github.com/dp1x/frontier/actions/runs/52169968329>): the
comparator rejected the sorry-stubbed solution with
`Illegal axiom detected: 'sorryAx'`.

## Live absence gate (2026-12-27T20:53:56Z)

Checked six repositories with the GitHub recursive tree API (recording each
`truncated` flag) plus targeted code search `repo:<owner>/<repo> <keyword>`
(recording result truncation flags), `docs/1000.yaml` at `v4.36.0` and
`master`, and open `mathlib4` PR/issue searches. Absence in truncated
retrievals is not proof of absence. No complete proof of the locked statement
or open `mathlib4` PR was found in `mathlib4`; open PR/issue queries were
`4` (all zero: `false`; an unrelated open PR #41477
matched the broad "Ky Fan" phrase search in the Ky Fan target).

- `mathlib4` head `edb16c160bec` (tree 9,598 blob paths, `truncated: false`): path hits {'kyfan': 0}; code search `KyFan`=0, `Ky Fan`=0.
- `TauCeti` head `cfcbe3fbcc2f` (tree 53,036 blob paths, `truncated: true`): path hits {'kyfan': 9}; code search `KyFan`=52.
- `lean-pool` head `46a610aed8f0` (tree 54,320 blob paths, `truncated: true`): path hits {'kyfan': 15}; code search `KyFan`=203 (truncated).
- `lemma` head `0ad2c2673cc5` (tree 38,549 blob paths, `truncated: true`): path hits {'kyfan': 1}; code search `KyFan`=7.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated: true`): path hits {'kyfan': 0}; code search `KyFan`=0.
- `open-math-agents` head `5d5e326dab61` (tree 54,646 blob paths, `truncated: true`): path hits {'kyfan': 0}; code search `KyFan`=8.

- `docs/1000.yaml` matches at `v4.36.0` and `master`: (none); none is the
  target theorem.
- **External overlaps disclosed (not in Mathlib; no proof text copied):**
- mathlib4: tree path hits 0, code search KyFan 0 and "Ky Fan" 0 (truncated=false); docs/1000.yaml v4.36.0 and master contain 0 raw/title matches for KyFan/Ky Fan forms. Open PR #41477 (Hilbert-Schmidt inner product and norm) matched the broad open-PR search for "Ky Fan" but its body is about linear-map Hilbert-Schmidt norm, not the 1950 scalar mean inequality.
- TauCetiProject/TauCeti: 9 tree path hits are Ky Fan matrix/operator-norm/eigenvalue/seminorm files under Analysis/InnerProductSpace, Analysis/Matrix/Eigenvalues, Analysis/OperatorIdeal (e.g. TauCeti/Analysis/InnerProductSpace/KyFan.lean, Spectral/KyFan/Gap.lean, UnitarilyInvariantSeminorm/KyFan.lean). Code search returned 52 files in the same Ky Fan norm/operator-ideal domain. None states the scalar H(x)/H(1-x) <= G/G' <= A/A' inequality.
- LeanPool/lean-pool: 15 tree path hits are DavisKahan Ky Fan norm/operator-ideal/double-angle files (e.g. LeanPool/DavisKahan/DavisKahan/Sources/DavisKahan1970/Ideals/KyFanNorm.lean, SharpKyFan.lean); code search returned 203 hits, truncated at the first 100 returned items (items_truncated=true), all inspected sample paths are Ky Fan norm/operator-ideal files. Truncated retrieval is not proof of absence; no scalar mean inequality found in paths/analyzed files.
- math-proof/lemma: 1 tree path hit (Def/Analysis/InnerProductSpace/KyFan.lean) and 7 code-search hits are the Ky Fan eigenvalue inequality of Weyl type (Theorem/Analysis/InnerProductSpace/KyFan.lean: source Ky Fan, On a theorem of Weyl concerning eigenvalues of linear transformations, PNAS 1949; theorem ky_fan_eigenvalue_sum_le). Matrix eigenvalue result, not the 1950 scalar means inequality.
- facebookresearch/atlas-lean: tree path hits 0, code search KyFan 0 (truncated=false).
- lefttosolve2/open-math-agents: 8 code-search hits (truncated=false): statements/proofs mo-35695 = Ky Fan metric on probability space (kyFan metric); mo-402314 = Ky Fan variational principle/eigenvalue-sum subadditivity; mo-89880 = Ky Fan bound for top two eigenvalues; mo-199408 and two VCDimConvex proofs = Ky Fan mod-2 parity lemma / combinatorial Borsuk-Ulam. All are distinct from the scalar harmonic/geometric/arithmetic mean inequality.

This certification is of the locked Challenge statements via our own Solution;
it is not a claim of novelty or priority, and the external overlaps above
substantially predate this work.

## References

- The project brief attributes the theorem to the named author/year in the
  Challenge docstring; bibliographic details were not independently verified in
  this workspace.
