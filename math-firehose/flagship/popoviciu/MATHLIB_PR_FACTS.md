# Mathlib upstream facts — Popoviciu's inequality for convex functions (general n and n = 3)

**Facts only. This is not PR text.** A human must write any Mathlib PR, review, or
Zulip prose and make any attribution or placement decision.

Collected 2026-12-27 via `gh api` / `curl` (no web search tool).

## Target and absence in Mathlib

- `mathlib4` `docs/1000.yaml` at `v4.36.0` and `master`: matches (none);
  no target theorem entry.
- `mathlib4` recursive tree API at `master` (`6da0f12ac0af`, 9,597 blob paths,
  `truncated: false`): no Bonse / Farhadian / Popoviciu / Aczel path hit; the
  only Popoviciu code-search hit is `Mathlib/Probability/Moments/Variance.lean`
  (variance Popoviciu, not convex Popoviciu).
- `mathlib4` code search (`search/code`): Bonse 0, Farhadian 0, Popoviciu 1
  (variance), Aczel 0, Aczél 0; no result list truncated.
- `mathlib4` open PRs and issues (`search/issues`): Bonse/Farhadian/Popoviciu/
  Aczel/Aczél queries all total counts 0 (2 queries for this target).
- No complete Lean 4 proof of the locked statement was found in `mathlib4` or
  an open `mathlib4` PR. Related Mathlib infrastructure exists: `Nat.nth`,
  `Nat.bertrand`, `Nat.nth_add_one_le_iff`, `ConvexOn`, `Tuple.sortDesc`,
  `finProdFinEquiv`, and `Finset.sum_mul_sq_le_sq_mul_sq`.

## Live 4-check absence gate (2026-12-27)

Trees for TauCeti, LeanPool, math-proof/lemma, atlas-lean, and
open-math-agents are `truncated: true`; targeted `search/code` queries were
run per repository and result truncation flags recorded:

- `mathlib4` head `6da0f12ac0af` (tree 9,597 blob paths, `truncated: false`): path hits {'popoviciu': 0}; code search `Popoviciu`=1.
- `TauCeti` head `47b8dff129a7` (tree 53,037 blob paths, `truncated: true`): path hits {'popoviciu': 0}; code search `Popoviciu`=4.
- `lean-pool` head `ac8ee5c36e28` (tree 54,316 blob paths, `truncated: true`): path hits {'popoviciu': 0}; code search `Popoviciu`=5.
- `lemma` head `0ad2c2673cc5` (tree 38,549 blob paths, `truncated: true`): path hits {'popoviciu': 0}; code search `Popoviciu`=0.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated: true`): path hits {'popoviciu': 0}; code search `Popoviciu`=0.
- `open-math-agents` head `97cc9afcbfb7` (tree 54,967 blob paths, `truncated: true`): path hits {'popoviciu': 0}; code search `Popoviciu`=3.

**External overlaps disclosed (not in Mathlib; no proof text copied):**
- mathlib4 Mathlib/Probability/Moments/Variance.lean (561 lines, 0 banned tokens; code search Popoviciu=1; Popoviciu variance inequality comment at line 514 / variance_le_sq_of_bounded, not convex Popoviciu's inequality).
- TauCetiProject/TauCeti TauCeti/Probability/Moments/Pi.lean (180 lines, 0 banned tokens; applies variance Popoviciu / variance_le_sq_of_bounded), TauCeti/Probability/Moments/Covariance/Gruss.lean (99 lines, 0 banned; uses variance Popoviciu for Gruss inequality), TauCeti/Analysis/SpecialFunctions/Bernstein.lean (295 lines, 0 banned; Popoviciu's estimate for Bernstein polynomials / modulus of continuity, not the general convex-function inequality), TauCeti/RingTheory/PowerSeries/Reciprocity.lean (219 lines, 0 banned; Popoviciu reciprocity for linear recurrences, unrelated).
- LeanPool/lean-pool LeanPool/ShellsortMean/ProductVariance.lean (109 lines, 0 banned; variance Popoviciu bound), LeanPool/Zeta5Irrational/Growth/TailPrime.lean (573 lines, 0 banned; finite-sum variance-type popoviciu lemma line 87), LeanPool/IrregularRegular/ProductVariance.lean (201 lines, 0 banned; variance Popoviciu), LeanPool/FormalLearningTheory/PureMath/Concentration.lean (159 lines, 0 banned; variance Popoviciu), LeanPool/FormalLearningTheory/Theorem/Separation.lean (1214 lines, 0 banned; variance Popoviciu).
- lefttosolve2/open-math-agents statements/mo-442057.lean (122 lines, contains sorry; Popoviciu modulus-of-continuity bound) and proofs/mo-442057.lean (1187 lines, 0 banned; Popoviciu bound for Bernstein approximation); proofs/arxiv-2212.03571.lean (2548 lines, 0 banned; private lemma popoviciu_ineq line 1024 is the variance-type inequality sum x_i^2 <= n/4 (max-min)^2). None is the convex Popoviciu inequality of Challenge.lean.

## Formal declaration

Locked statement in `Challenge.lean`:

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

The theorem is the locked Challenge statement `popoviciu_inequality`. The proof uses only Mathlib definitions (`ConvexOn`, `Fin`, `Finset.sum`, `finProdFinEquiv`, `Tuple.sortDesc`).

## Proof method (summary)

defines `prefixSum`, `diffSet`, `diffCount`, and `tTrans`; proves prefix-sum and product/sum splitting identities, the nonnegative-sum equality lemma, `card_filter_val_lt`, and the basic `tTrans` evaluation and total-sum lemmas (ported from the project's Phase 30 Karamata infrastructure); proves `popoviciu_three` from `popoviciu_general` at n = 3 using `![x,y,z]`, `Fin.sum_univ_three`, and normalizes the three midpoint terms; assembles `popoviciu_inequality_aux`.

## CI facts

- Certified at commit `31f37f581b51d87a7b276b52186d3792be39ee5d` by run <https://github.com/dp1x/frontier/actions/runs/52159892735>.
- Reject-sorry smoke run: dispatch 52155575822 (<https://github.com/dp1x/frontier/actions/runs/52155575822>), comparator
  reported `Illegal axiom detected: 'sorryAx'`.
- lake build jobs: 18,270 (build log)
- comparator Solution build jobs: 18,267 (comparator log)
- lean4lean checked declarations: 10,459
- con-leche accepted declarations: 10,458
- con-ron accepted declarations: 10,458
- build log warning lines: 21
- comparator log warning lines: 21
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- Comparator exit 0; all six kernels accepted.
- Warning lines are module-system notices for umbrella `Mathlib` imports
  (`Challenge.lean`, Solution modules, `Solution.lean`), the intentional
  `Challenge.lean` `sorry`, and any linter unused-variable notice; no
  proof-logic warnings or deprecated-lemma warnings.
- Verification was CI-only; no local Lean build is evidence.
- This certification is not independent human review and not a priority claim;
  external overlaps are disclosed above.
