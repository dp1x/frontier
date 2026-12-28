# Mathlib upstream facts - Alzer's additive Ky Fan inequality (1988)

**Facts only. This is not PR text.** A human must write any Mathlib PR, review,
or Zulip prose and make any attribution or placement decision.

Collected 2026-12-28 via GitHub API (live absence gate recorded
2026-12-28T22:29:22Z).

## Target and absence in Mathlib

- `mathlib4` `docs/1000.yaml` at `v4.36.0` and `master`: matches (none); no
  target theorem entry.
- `mathlib4` open PRs and issues (`search/issues`): 4
  queries for this target, all-zero flag
  `true`.
- No complete Lean 4 proof of the locked statement was found in `mathlib4` or
  an open `mathlib4` PR. The live gate's six-repository tree/code results and
  truncation flags are recorded below and in `VERIFICATION.json`.

## Live absence gate (2026-12-28T22:29:22Z)

Trees for TauCeti, LeanPool, math-proof/lemma, atlas-lean, and open-math-agents
are `truncated: true` in the recursive API; targeted `search/code` queries were
run per repository and result truncation flags recorded:

- `mathlib4` head `7afdd1c2b034` (tree 9,598 blob paths, `truncated:false`): path hits `{"alzer-ky-fan": 0}`; code search Alzer=6.
- `TauCeti` head `147373006159` (tree 53,220 blob paths, `truncated:true`): path hits `{"alzer-ky-fan": 1}`; code search Alzer=229 (truncated).
- `lean-pool` head `f0702aaad325` (tree 54,327 blob paths, `truncated:true`): path hits `{"alzer-ky-fan": 10}`; code search Alzer=440 (truncated).
- `lemma` head `78409ec218eb` (tree 38,591 blob paths, `truncated:true`): path hits `{"alzer-ky-fan": 1}`; code search Alzer=68.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated:true`): path hits `{"alzer-ky-fan": 0}`; code search Alzer=0.
- `open-math-agents` head `17e1c40d8495` (tree 51,441 blob paths, `truncated:true`): path hits `{"alzer-ky-fan": 5}`; code search Alzer=337 (truncated).

**External overlaps disclosed (not in Mathlib; no proof text copied):**
- mathlib4: tree path hits 0 for Alzer; code search 'Alzer' total 6 (truncated=false), all sampled hits are unrelated substrings/names (isInitialZero, evalNatDescFactorialZero, uniqueGalZero, isTerminalZero in Fin/NormNum/Galois/SimplexCategory files), not Alzer's additive Ky Fan inequality; docs/1000.yaml at v4.36.0 and master 0 matches; 4 mathlib4 open PR/issue queries all total 0.
- TauCetiProject/TauCeti: 1 path hit TauCeti/Analysis/SpecialFunctions/IncompleteGamma/RealZeros.lean (unrelated incomplete-gamma zeros); code search Alzer total 229, truncated at 100 returned items (items_truncated=true), sampled paths are Gamma/Stirling, ring theory, topology, number theory and measure theory files; no additive Ky Fan statement found. Truncated retrieval is not proof of absence.
- LeanPool/lean-pool: 10 path hits are zero-locus/zero-extension files containing substring 'alZero' (AnomalousRegularization, CCDN IdealZeroLocus, ErdosMatchingThree IntervalZero, FastDynamo VerticalZeroExtend, etc.); code search Alzer total 440 truncated at 100 (items_truncated=true); sampled paths are zero-locus/analysis/topology files, no additive Ky Fan statement found.
- math-proof/lemma: 1 path hit DualZero.lean and 68 code hits are 'alZero' / 'Salzer–Levine' names (Pollock tetrahedral conjecture reductions/citations), not Alzer's 1988 inequality.
- facebookresearch/atlas-lean: path 0 and code search Alzer 0 (truncated=false).
- lefttosolve2/open-math-agents: 5 path hits are PollocksConjecture ... salzer_levine reductions/proofs; code search Alzer 337 truncated at 100 (items_truncated=true), sampled hits are the same Salzer–Levine tetrahedral files plus unrelated statements; no additive Ky Fan inequality found.

## Formal declaration

Locked statement in `Challenge.lean`:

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

The theorem is the locked Challenge statement `alzer_ky_fan`; helper
definitions are restated verbatim in `Solution/Alzer/Helpers.lean`
because the Solution cannot import `Challenge`. The proof is classical.

## Proof method (summary)

The minimizer of `F z = akG (1 - z) - akG z` on the compact set `K x` has strictly positive entries after the zero-elimination perturbation in `NoZero`/`NoZeroAux`. Directional derivatives along the sum-preserving `bumpPath` perturbations give monotonicity of `psi` and local stationarity. Equality is reduced to the two extreme values and the power-product identity for `rfun t = t / (1 - t)`, yielding constancy.

Solution modules:

- `Solution/Alzer/Equality.lean` (219 lines)
- `Solution/Alzer/EqualityHalf.lean` (145 lines)
- `Solution/Alzer/Helpers.lean` (133 lines)
- `Solution/Alzer/Main.lean` (109 lines)
- `Solution/Alzer/Minimizer.lean` (39 lines)
- `Solution/Alzer/NoZero.lean` (138 lines)
- `Solution/Alzer/NoZeroAux.lean` (220 lines)
- `Solution/Alzer/Path.lean` (76 lines)
- `Solution/Alzer/PsiAlgebra.lean` (91 lines)
- `Solution/Alzer/Variation.lean` (197 lines)
- `Solution.lean` (9 lines)

## CI facts

- Certified at commit `beb57d432f8eccad28677cf916b6d87c5ddc18d0` by run <https://github.com/dp1x/frontier/actions/runs/52411562351>.
- Reject-sorry smoke run: dispatch 52398189969 (<https://github.com/dp1x/frontier/actions/runs/52398189969>), comparator
  reported `Illegal axiom detected: 'sorryAx'`.
- lake build jobs: 18,274 (build log)
- comparator Solution build jobs: 18,271 (comparator log)
- lean4lean checked declarations: 27,684
- con-leche accepted declarations: 27,683
- con-ron accepted declarations: 27,683
- build log warning lines: 10
- comparator log warning lines: 10
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- Comparator exit 0; all six kernels accepted.
- Warning lines are module-system notices for umbrella `Mathlib` imports
  (`Challenge.lean`, Solution modules, `Solution.lean`), the intentional
  `Challenge.lean` `sorry`, and any linter style or unused-variable notice; no
  proof-logic warnings or deprecated-lemma warnings.
- Verification was CI-only; no local Lean build is evidence.
- This certification is not independent human review and not a priority claim;
  external overlaps are disclosed above.
