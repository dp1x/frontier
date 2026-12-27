# Popoviciu's inequality for convex functions (general n and n = 3)

Flagship Lean project certifying the locked Challenge statement for Popoviciu's inequality for convex functions (general n and n = 3)
(`popoviciu_inequality`) with Lean 4.36.0 / Mathlib v4.36.0 on GitHub Actions
`ubuntu-latest`. Verification is CI-only under repository policy; no local Lean
compilation is evidence.

## Locked challenge (`Challenge.lean`)

```lean
import Mathlib

/-- **Popoviciu's inequality (1965)** for convex real functions:
    (1) General `n ≥ 2` form: `(n-1) ∑ f((S - xᵢ)/(n-1)) ≤ ∑ f(xᵢ) + n(n-2) f(S/n)`.
    (2) Classical 3-variable form: `2 (f((x+y)/2) + f((y+z)/2) + f((z+x)/2)) ≤ f(x)+f(y)+f(z)+3f((x+y+z)/3)`. -/
theorem popoviciu_inequality {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f) :
    (∀ {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ), (∀ i, x i ∈ s) →
      let S : ℝ := ∑ i : Fin n, x i
      ((n : ℝ) - 1) * ∑ i : Fin n, f ((S - x i) / ((n : ℝ) - 1)) ≤
        (∑ i : Fin n, f (x i)) + ((n : ℝ) * ((n : ℝ) - 2)) * f (S / (n : ℝ))) ∧
    (∀ x y z : ℝ, x ∈ s → y ∈ s → z ∈ s →
      2 * (f ((x + y) / 2) + f ((y + z) / 2) + f ((z + x) / 2)) ≤
        f x + f y + f z + 3 * f ((x + y + z) / 3)) := by
  sorry
```

## Proof architecture

All Solution modules are below 300 lines (zero `sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, or
`decide := true`):

- `Solution/Popoviciu/Basics.lean` (133 lines): defines `prefixSum`, `diffSet`, `diffCount`, and `tTrans`; proves prefix-sum and product/sum splitting identities, the nonnegative-sum equality lemma, `card_filter_val_lt`, and the basic `tTrans` evaluation and total-sum lemmas (ported from the project's Phase 30 Karamata infrastructure).
- `Solution/Popoviciu/DescentSetup.lean` (174 lines): defines `DescentSetup` and proves `exists_descent_setup`: for sorted `q ≠ p` with equal sums and dominated prefix sums, finds `j < k` and an explicit T-transform step size `t ∈ (0,1)` improving majorization.
- `Solution/Popoviciu/Descent.lean` (251 lines): proves `exists_tTrans_descent_basic`: the T-transform from `DescentSetup` preserves `Antitone`, all prefix-sum inequalities, and the total sum.
- `Solution/Popoviciu/Hinge.lean` (150 lines): proves `hinge_to_prefix` (the hinge inequality `∑ max(q i - c) 0 ≤ ∑ max(p i - c) 0` implies prefix-sum dominance for antitone sequences) and `hinge_popoviciu` (the finite-sum hinge bound `∑ max(T - t_i,0) ≤ ∑ max(t_i,0) + (n-2) max(T,0)`).
- `Solution/Popoviciu/HingeData.lean` (152 lines): proves `popoviciu_hinge_aux`: reindexes the Fin (n*(n-1)) vectors onto `Fin n × Fin (n-1)` and verifies the hinge inequality for the Popoviciu vectors.
- `Solution/Popoviciu/Karamata.lean` (193 lines): proves `tTrans_diff_lt` (strict decrease of mismatch count), `sum_tTrans_le` (the `ConvexOn` T-transform inequality and membership preservation), `karamata_of_sorted` (strong induction on mismatch count), and `karamata_general` (sorting via `Tuple.sortDesc` + `hinge_to_prefix`).
- `Solution/Popoviciu/General.lean` (220 lines): proves `popoviciu_general`: constructs `p` (n copies of `x_i` interleaved with n-2 copies of the mean on `Fin n × Fin (n-1)`) and `q` (n-1 copies of `(S - x_i)/(n-1)`), verifies `avg ∈ s` via `Convex.sum_mem`, computes both f-sums and value sums, and applies `karamata_general`.
- `Solution/Popoviciu/Main.lean` (49 lines): proves `popoviciu_three` from `popoviciu_general` at n = 3 using `![x,y,z]`, `Fin.sum_univ_three`, and normalizes the three midpoint terms; assembles `popoviciu_inequality_aux`.
- `Solution.lean` (12 lines): root-namespace wrapper matching `Challenge.lean`.

The theorem is the locked Challenge statement `popoviciu_inequality`. The proof uses only Mathlib definitions (`ConvexOn`, `Fin`, `Finset.sum`, `finProdFinEquiv`, `Tuple.sortDesc`).

## CI certification

Run <https://github.com/dp1x/frontier/actions/runs/52159892735> certifies commit
`31f37f581b51d87a7b276b52186d3792be39ee5d` on `feat/math-firehose`:

- lake build jobs: 18,270 (build log)
- comparator Solution build jobs: 18,267 (comparator log)
- lean4lean checked declarations: 10,459
- con-leche accepted declarations: 10,458
- con-ron accepted declarations: 10,458
- build log warning lines: 21
- comparator log warning lines: 21
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- all six kernels accept: Lean paranoid, `lean4lean`, `nanoda`, `con-leche`
  (`--verified`), `con-ron` (`--verified`), and Lean default;
- no `sorryAx` or introduced axioms; warning lines are module-system notices
  for the umbrella `Mathlib` imports (`Challenge.lean`, the Solution modules,
  `Solution.lean`), the intentional `Challenge.lean` `sorry` declaration, and
  any linter unused-variable notice (build/comparator logs each have
  21 and 21 warning lines respectively; no
  proof-logic warnings or deprecated-lemma warnings).

## Reproducing

Local Lean/Lake compilation is intentionally not run in this workspace.
Trigger CI with:

```bash
gh workflow run flagship-popoviciu.yml --ref feat/math-firehose -f expect=accept
```

The reject-sorry smoke test is dispatch 52155575822 (<https://github.com/dp1x/frontier/actions/runs/52155575822>): the
comparator rejected the sorry-stubbed solution with
`Illegal axiom detected: 'sorryAx'`.

## Live absence gate (2026-12-27T18:51:33Z)

Checked six repositories with the GitHub recursive tree API (recording each
`truncated` flag) plus targeted code search `repo:<owner>/<repo> <keyword>`
(recording result truncation flags), `docs/1000.yaml` at `v4.36.0` and
`master`, and open `mathlib4` PR/issue searches. Absence in truncated
retrievals is not proof of absence. No complete proof of the locked statement
or open `mathlib4` PR was found in `mathlib4`; open PR/issue queries were
`2` (all zero: `true`).

- `mathlib4` head `6da0f12ac0af` (tree 9,597 blob paths, `truncated: false`): path hits {'popoviciu': 0}; code search `Popoviciu`=1.
- `TauCeti` head `47b8dff129a7` (tree 53,037 blob paths, `truncated: true`): path hits {'popoviciu': 0}; code search `Popoviciu`=4.
- `lean-pool` head `ac8ee5c36e28` (tree 54,316 blob paths, `truncated: true`): path hits {'popoviciu': 0}; code search `Popoviciu`=5.
- `lemma` head `0ad2c2673cc5` (tree 38,549 blob paths, `truncated: true`): path hits {'popoviciu': 0}; code search `Popoviciu`=0.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated: true`): path hits {'popoviciu': 0}; code search `Popoviciu`=0.
- `open-math-agents` head `97cc9afcbfb7` (tree 54,967 blob paths, `truncated: true`): path hits {'popoviciu': 0}; code search `Popoviciu`=3.

- `docs/1000.yaml` matches at `v4.36.0` and `master`: (none); none is the
  target theorem.
- **External overlaps disclosed (not in Mathlib; no proof text copied):**
- mathlib4 Mathlib/Probability/Moments/Variance.lean (561 lines, 0 banned tokens; code search Popoviciu=1; Popoviciu variance inequality comment at line 514 / variance_le_sq_of_bounded, not convex Popoviciu's inequality).
- TauCetiProject/TauCeti TauCeti/Probability/Moments/Pi.lean (180 lines, 0 banned tokens; applies variance Popoviciu / variance_le_sq_of_bounded), TauCeti/Probability/Moments/Covariance/Gruss.lean (99 lines, 0 banned; uses variance Popoviciu for Gruss inequality), TauCeti/Analysis/SpecialFunctions/Bernstein.lean (295 lines, 0 banned; Popoviciu's estimate for Bernstein polynomials / modulus of continuity, not the general convex-function inequality), TauCeti/RingTheory/PowerSeries/Reciprocity.lean (219 lines, 0 banned; Popoviciu reciprocity for linear recurrences, unrelated).
- LeanPool/lean-pool LeanPool/ShellsortMean/ProductVariance.lean (109 lines, 0 banned; variance Popoviciu bound), LeanPool/Zeta5Irrational/Growth/TailPrime.lean (573 lines, 0 banned; finite-sum variance-type popoviciu lemma line 87), LeanPool/IrregularRegular/ProductVariance.lean (201 lines, 0 banned; variance Popoviciu), LeanPool/FormalLearningTheory/PureMath/Concentration.lean (159 lines, 0 banned; variance Popoviciu), LeanPool/FormalLearningTheory/Theorem/Separation.lean (1214 lines, 0 banned; variance Popoviciu).
- lefttosolve2/open-math-agents statements/mo-442057.lean (122 lines, contains sorry; Popoviciu modulus-of-continuity bound) and proofs/mo-442057.lean (1187 lines, 0 banned; Popoviciu bound for Bernstein approximation); proofs/arxiv-2212.03571.lean (2548 lines, 0 banned; private lemma popoviciu_ineq line 1024 is the variance-type inequality sum x_i^2 <= n/4 (max-min)^2). None is the convex Popoviciu inequality of Challenge.lean.

This certification is of the locked Challenge statements via our own Solution;
it is not a claim of novelty or priority, and the external overlaps above
substantially predate this work.

## References

- The project brief attributes the theorem to the named author/year in the
  Challenge docstring; bibliographic details were not independently verified in
  this workspace.
