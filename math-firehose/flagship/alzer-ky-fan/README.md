# Alzer's additive Ky Fan inequality (1988) with equality characterization (Lean 4 kernel-verified)

Flagship Lean project certifying the locked Challenge statement for Alzer's additive Ky Fan inequality (1988)
(`alzer_ky_fan`) with Lean 4.36.0 / Mathlib v4.36.0 on GitHub Actions
`ubuntu-latest`. Verification is CI-only under repository policy; no local Lean
compilation is evidence.

## Locked challenge (`Challenge.lean`)

```lean
import Mathlib

/-- Arithmetic mean on `Fin n`. -/
noncomputable def akA {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, x i) / (n : ℝ)

/-- Geometric mean on `Fin n`. -/
noncomputable def akG {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∏ i : Fin n, x i) ^ ((n : ℝ)⁻¹)

/-- **Alzer's additive Ky Fan inequality (1988)** with exact equality characterization:
    for `n ≥ 1` and `xᵢ ∈ (0, 1/2]`, `A(1 - x) - G(1 - x) ≤ A(x) - G(x)`,
    with equality iff all `xᵢ` are equal. -/
theorem alzer_ky_fan {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i : Fin n, 0 < x i ∧ x i ≤ 1 / 2) :
    let y : Fin n → ℝ := fun i => 1 - x i
    akA y - akG y ≤ akA x - akG x ∧
    (akA y - akG y = akA x - akG x ↔ ∀ i j : Fin n, x i = x j) := by
  sorry
```

## Proof architecture

All Solution modules are at most 220 lines (zero `sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, or
`decide := true`). The theorem is the locked Challenge statement
`alzer_ky_fan`; helper definitions are restated verbatim in
`Solution/Alzer/Helpers.lean` because the Solution cannot import
`Challenge`. The proof is classical; its exported axioms are exactly `propext`,
`Classical.choice`, and `Quot.sound`.

- `Solution/Alzer/Equality.lean` (219 lines): proves the general equality characterization by reducing to the two extreme values and a power-product identity.
- `Solution/Alzer/EqualityHalf.lean` (145 lines): proves the equality characterization when some coordinate equals `1/2`.
- `Solution/Alzer/Helpers.lean` (133 lines): restates root `akA` and `akG`; proves `akA_one_sub`, positivity, normalization, `akG_div`, `akG_const`, `akG_exp_log`, defines `F`, `K`, `psi`, ratio cross-multiplication lemmas, and continuity of `F`.
- `Solution/Alzer/Main.lean` (109 lines): assembles the minimizer, zero elimination, monotonicity, and equality cases into `alzer_ky_fan_aux`.
- `Solution/Alzer/Minimizer.lean` (39 lines): proves compactness of `K x` and existence of a minimizer of `F` on `K x`.
- `Solution/Alzer/NoZero.lean` (138 lines): proves every minimizer of `F` on `K x` is strictly positive by choosing a small zero-removal step.
- `Solution/Alzer/NoZeroAux.lean` (220 lines): constructs the scaled zero-removal perturbation estimates (`nzM`, `nzC`, `no_zero_finish`) controlling the geometric-mean factors.
- `Solution/Alzer/Path.lean` (76 lines): defines the two-coordinate zero-sum perturbation `bumpPath` and proves its zero, coordinate, sum, and product identities.
- `Solution/Alzer/PsiAlgebra.lean` (91 lines): proves monotonicity and equality algebra for `psi` and the ratio map `t ↦ t/(1-t)`.
- `Solution/Alzer/Variation.lean` (197 lines): computes directional derivatives of `akG` and `F` along bump paths and derives `psi_le_of_isMinOn` at a minimizer.
- `Solution.lean` (9 lines): root-namespace wrapper matching `Challenge.lean`.

The minimizer of `F z = akG (1 - z) - akG z` on the compact set `K x` has strictly positive entries after the zero-elimination perturbation in `NoZero`/`NoZeroAux`. Directional derivatives along the sum-preserving `bumpPath` perturbations give monotonicity of `psi` and local stationarity. Equality is reduced to the two extreme values and the power-product identity for `rfun t = t / (1 - t)`, yielding constancy.

## CI certification

Run <https://github.com/dp1x/frontier/actions/runs/52411562351> certifies commit `beb57d432f8eccad28677cf916b6d87c5ddc18d0` on `feat/math-firehose`:

- lake build jobs: 18,274 (build log)
- comparator Solution build jobs: 18,271 (comparator log)
- lean4lean checked declarations: 27,684
- con-leche accepted declarations: 27,683
- con-ron accepted declarations: 27,683
- build log warning lines: 10
- comparator log warning lines: 10
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- all six kernels accept: Lean paranoid, `lean4lean`, `nanoda`, `con-leche`
  (`--verified`), `con-ron` (`--verified`), and Lean default;
- no `sorryAx` or introduced axioms; warning lines are module-system notices for
  umbrella `Mathlib` imports (`Challenge.lean`, Solution modules, `Solution.lean`),
  the intentional `Challenge.lean` `sorry` declaration, and any linter style or
  unused-variable notices (build/comparator logs each have 10 and
  10 warning lines respectively; no proof-logic warnings or
  deprecated-lemma warnings).

## Reproducing

Local Lean/Lake compilation is intentionally not run in this workspace.
Trigger CI with:

```bash
gh workflow run flagship-alzer-ky-fan.yml --ref feat/math-firehose -f expect=accept
```

The reject-sorry smoke dispatch is 52398189969 (<https://github.com/dp1x/frontier/actions/runs/52398189969>): the
comparator rejected the sorry-stubbed solution with
`Illegal axiom detected: 'sorryAx'`.

## Live absence gate (2026-12-28T22:29:22Z)

Checked six repositories with the GitHub recursive tree API (recording each
`truncated` flag) plus targeted code search `repo:<owner>/<repo> <keyword>`
(recording result truncation flags), `docs/1000.yaml` at `v4.36.0` and
`master`, and open `mathlib4` PR/issue searches. tree and code_search truncated flags recorded; truncated retrieval is not proof of absence

- `mathlib4` head `7afdd1c2b034` (tree 9,598 blob paths, `truncated:false`): path hits `{"alzer-ky-fan": 0}`; code search Alzer=6.
- `TauCeti` head `147373006159` (tree 53,220 blob paths, `truncated:true`): path hits `{"alzer-ky-fan": 1}`; code search Alzer=229 (truncated).
- `lean-pool` head `f0702aaad325` (tree 54,327 blob paths, `truncated:true`): path hits `{"alzer-ky-fan": 10}`; code search Alzer=440 (truncated).
- `lemma` head `78409ec218eb` (tree 38,591 blob paths, `truncated:true`): path hits `{"alzer-ky-fan": 1}`; code search Alzer=68.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated:true`): path hits `{"alzer-ky-fan": 0}`; code search Alzer=0.
- `open-math-agents` head `17e1c40d8495` (tree 51,441 blob paths, `truncated:true`): path hits `{"alzer-ky-fan": 5}`; code search Alzer=337 (truncated).
- `docs/1000.yaml` matches at `v4.36.0` and `master`: (none); none is the
  target theorem.
- `mathlib4` open PR/issue queries: 4;
  all-zero flag: `true`.
- **External overlaps disclosed (not in Mathlib; no proof text copied):**
  - mathlib4: tree path hits 0 for Alzer; code search 'Alzer' total 6 (truncated=false), all sampled hits are unrelated substrings/names (isInitialZero, evalNatDescFactorialZero, uniqueGalZero, isTerminalZero in Fin/NormNum/Galois/SimplexCategory files), not Alzer's additive Ky Fan inequality; docs/1000.yaml at v4.36.0 and master 0 matches; 4 mathlib4 open PR/issue queries all total 0.
  - TauCetiProject/TauCeti: 1 path hit TauCeti/Analysis/SpecialFunctions/IncompleteGamma/RealZeros.lean (unrelated incomplete-gamma zeros); code search Alzer total 229, truncated at 100 returned items (items_truncated=true), sampled paths are Gamma/Stirling, ring theory, topology, number theory and measure theory files; no additive Ky Fan statement found. Truncated retrieval is not proof of absence.
  - LeanPool/lean-pool: 10 path hits are zero-locus/zero-extension files containing substring 'alZero' (AnomalousRegularization, CCDN IdealZeroLocus, ErdosMatchingThree IntervalZero, FastDynamo VerticalZeroExtend, etc.); code search Alzer total 440 truncated at 100 (items_truncated=true); sampled paths are zero-locus/analysis/topology files, no additive Ky Fan statement found.
  - math-proof/lemma: 1 path hit DualZero.lean and 68 code hits are 'alZero' / 'Salzer–Levine' names (Pollock tetrahedral conjecture reductions/citations), not Alzer's 1988 inequality.
  - facebookresearch/atlas-lean: path 0 and code search Alzer 0 (truncated=false).
  - lefttosolve2/open-math-agents: 5 path hits are PollocksConjecture ... salzer_levine reductions/proofs; code search Alzer 337 truncated at 100 (items_truncated=true), sampled hits are the same Salzer–Levine tetrahedral files plus unrelated statements; no additive Ky Fan inequality found.

This certification is of the locked Challenge statement via our own Solution;
it is not a claim of novelty or priority, and external overlaps are disclosed
above. External material was used only as overlap disclosure and was not copied.
