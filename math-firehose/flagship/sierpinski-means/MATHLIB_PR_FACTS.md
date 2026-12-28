# Mathlib upstream facts - Sierpiński's means inequalities (1909)

**Facts only. This is not PR text.** A human must write any Mathlib PR, review,
or Zulip prose and make any attribution or placement decision.

Collected 2026-12-28 via GitHub API (live absence gate recorded
2026-12-28T22:29:22Z).

## Target and absence in Mathlib

- `mathlib4` `docs/1000.yaml` at `v4.36.0` and `master`: matches (none); no
  target theorem entry.
- `mathlib4` open PRs and issues (`search/issues`): 4
  queries for this target, all-zero flag
  `false`.
- No complete Lean 4 proof of the locked statement was found in `mathlib4` or
  an open `mathlib4` PR. The live gate's six-repository tree/code results and
  truncation flags are recorded below and in `VERIFICATION.json`.

## Live absence gate (2026-12-28T22:29:22Z)

Trees for TauCeti, LeanPool, math-proof/lemma, atlas-lean, and open-math-agents
are `truncated: true` in the recursive API; targeted `search/code` queries were
run per repository and result truncation flags recorded:

- `mathlib4` head `7afdd1c2b034` (tree 9,598 blob paths, `truncated:false`): path hits `{"sierpinski-means": 1}`; code search Sierpinski=7, Sierpiński=3.
- `TauCeti` head `147373006159` (tree 53,220 blob paths, `truncated:true`): path hits `{"sierpinski-means": 46}`; code search Sierpinski=52, Sierpiński=85.
- `lean-pool` head `f0702aaad325` (tree 54,327 blob paths, `truncated:true`): path hits `{"sierpinski-means": 1}`; code search Sierpinski=41, Sierpiński=25.
- `lemma` head `78409ec218eb` (tree 38,591 blob paths, `truncated:true`): path hits `{"sierpinski-means": 0}`; code search Sierpinski=12, Sierpiński=1.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated:true`): path hits `{"sierpinski-means": 0}`; code search Sierpinski=0, Sierpiński=0.
- `open-math-agents` head `17e1c40d8495` (tree 51,441 blob paths, `truncated:true`): path hits `{"sierpinski-means": 35}`; code search Sierpinski=180 (truncated), Sierpiński=105 (truncated).

**External overlaps disclosed (not in Mathlib; no proof text copied):**
- mathlib4: 1 tree path hit is Mathlib/Topology/ContinuousMap/T0Sierpinski.lean (Sierpinski topology); code searches Sierpinski=7 and Sierpiński=3 (both truncated=false), all topology/order/ordinal/reference hits; docs/1000.yaml v4.36.0 and master 0 matches; 4 open PR/issue queries: Sierpinski/Sierpiński issue=0 each, open PR total 3 each all the same unrelated topology/continuum-hypothesis PRs #43537, #46335, #46403 (no mean inequality).
- TauCetiProject/TauCeti: 46 path hits are SierpinskiGasket/* analysis files and Topology/Order/Sierpinski.lean; code searches Sierpinski=52 and Sierpiński=85 (both truncated=false) are gasket/topology/measure/order files; no arithmetic-geometric-harmonic mean inequality found.
- LeanPool/lean-pool: 1 path hit LeanPool/AxQM/ToMathlib/Analysis/Convex/SierpinskiMidpoint.lean is Sierpinski's midpoint-convex theorem (different theorem); code searches Sierpinski=41 and Sierpiński=25 (both truncated=false), all topology/Sierpinski-space/domain-theory/continuum hits; no mean-inequality statement found.
- math-proof/lemma: 0 path hits; code searches Sierpinski=12 and Sierpiński=1 (both truncated=false), measure-theoretic atomless/Bang-Zsigmondy references, no mean inequality.
- facebookresearch/atlas-lean: path 0 and code searches both 0 (truncated=false).
- lefttosolve2/open-math-agents: 35 path hits are SierpinskiEgyptianFractionConjecture, SierpinskiNumber (Sierpinski/Riesel numbers), and sierpinski-pentagon-cycle-entry-conjecture; code searches Sierpinski=180 and Sierpiński=105 are both truncated at 100 returned items (items_truncated=true); sampled hits are Egyptian-fraction/number-theory/proposal files; no arithmetic-geometric-harmonic mean inequality found. Truncated retrieval is not proof of absence.

## Formal declaration

Locked statement in `Challenge.lean`:

```lean
import Mathlib

/-- Prefix arithmetic mean of the first `k` entries of `x : ℕ → ℝ`. -/
noncomputable def spA (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.range k, x i) / (k : ℝ)

/-- Prefix geometric mean of the first `k` entries of `x : ℕ → ℝ`. -/
noncomputable def spG (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∏ i ∈ Finset.range k, x i) ^ ((k : ℝ)⁻¹)

/-- Prefix harmonic mean of the first `k` entries of `x : ℕ → ℝ`. -/
noncomputable def spH (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) / ∑ i ∈ Finset.range k, (x i)⁻¹

/-- **Sierpiński's inequalities (1909)** with exact equality characterizations and
    the monotone step refinement: for `n ≥ 1` and `xᵢ > 0`,
    `A(x) * H(x)^(n-1) ≤ G(x)^n ≤ A(x)^(n-1) * H(x)`,
    with equality on either side (for `n ≥ 3`) iff all `xᵢ` are equal. -/
theorem sierpinski_means :
    (∀ (x : ℕ → ℝ), (∀ i, 0 < x i) → ∀ n : ℕ, 1 ≤ n →
      let R : ℕ → ℝ := fun k => spA x k ^ (k - 1) * spH x k / spG x k ^ k
      (R n ≤ R (n + 1)) ∧
      (2 ≤ n → (R n = R (n + 1) ↔ (∀ i < n, x i = x 0) ∧ x n = spA x n))) ∧
    (∀ {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i),
      let A := (∑ i : Fin n, x i) / (n : ℝ)
      let G := (∏ i : Fin n, x i) ^ ((n : ℝ)⁻¹)
      let H := (n : ℝ) / ∑ i : Fin n, (x i)⁻¹
      G ^ n ≤ A ^ (n - 1) * H ∧
      A * H ^ (n - 1) ≤ G ^ n ∧
      (3 ≤ n → (G ^ n = A ^ (n - 1) * H ↔ ∀ i j : Fin n, x i = x j)) ∧
      (3 ≤ n → (A * H ^ (n - 1) = G ^ n ↔ ∀ i j : Fin n, x i = x j))) := by
  sorry
```

The theorem is the locked Challenge statement `sierpinski_means`; helper
definitions are restated verbatim in `Solution/Sierpinski/Helpers.lean`
because the Solution cannot import `Challenge`. The proof is classical.

## Proof method (summary)

Cauchy/Titu gives AM-HM equality, Bernoulli's inequality gives the Rado prefix step `R n <= R (n+1)` and its equality cases, and the finite inequalities follow by extending a `Fin n` sequence to `ℕ` and passing through the prefix ratio. The lower bound follows by applying the upper bound to the reciprocal sequence.

Solution modules:

- `Solution/Sierpinski/Const.lean` (78 lines)
- `Solution/Sierpinski/Helpers.lean` (213 lines)
- `Solution/Sierpinski/Main.lean` (117 lines)
- `Solution/Sierpinski/Rado.lean` (149 lines)
- `Solution/Sierpinski/Step.lean` (117 lines)
- `Solution/Sierpinski/Upper.lean` (179 lines)
- `Solution.lean` (17 lines)

## CI facts

- Certified at commit `fa3371358303a2623aefda17e1b6cf02ea830d0c` by run <https://github.com/dp1x/frontier/actions/runs/52408353258>.
- Reject-sorry smoke run: dispatch 52398190138 (<https://github.com/dp1x/frontier/actions/runs/52398190138>), comparator
  reported `Illegal axiom detected: 'sorryAx'`.
- lake build jobs: 18,266 (build log)
- comparator Solution build jobs: 18,263 (comparator log)
- lean4lean checked declarations: 16,981
- con-leche accepted declarations: 16,980
- con-ron accepted declarations: 16,980
- build log warning lines: 17
- comparator log warning lines: 17
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- Comparator exit 0; all six kernels accepted.
- Warning lines are module-system notices for umbrella `Mathlib` imports
  (`Challenge.lean`, Solution modules, `Solution.lean`), the intentional
  `Challenge.lean` `sorry`, and any linter style or unused-variable notice; no
  proof-logic warnings or deprecated-lemma warnings.
- Verification was CI-only; no local Lean build is evidence.
- This certification is not independent human review and not a priority claim;
  external overlaps are disclosed above.
