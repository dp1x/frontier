# Mathlib upstream facts — Farhadian–Ponomarenko generalization of Bonse's inequality and Bonse's inequality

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
  Aczel/Aczél queries all total counts 0 (4 queries for this target).
- No complete Lean 4 proof of the locked statement was found in `mathlib4` or
  an open `mathlib4` PR. Related Mathlib infrastructure exists: `Nat.nth`,
  `Nat.bertrand`, `Nat.nth_add_one_le_iff`, `ConvexOn`, `Tuple.sortDesc`,
  `finProdFinEquiv`, and `Finset.sum_mul_sq_le_sq_mul_sq`.

## Live 4-check absence gate (2026-12-27)

Trees for TauCeti, LeanPool, math-proof/lemma, atlas-lean, and
open-math-agents are `truncated: true`; targeted `search/code` queries were
run per repository and result truncation flags recorded:

- `mathlib4` head `6da0f12ac0af` (tree 9,597 blob paths, `truncated: false`): path hits {'bonse': 0, 'farhadian': 0}; code search `Bonse`=0, `Farhadian`=0.
- `TauCeti` head `47b8dff129a7` (tree 53,037 blob paths, `truncated: true`): path hits {'bonse': 0, 'farhadian': 0}; code search `Bonse`=0.
- `lean-pool` head `ac8ee5c36e28` (tree 54,316 blob paths, `truncated: true`): path hits {'bonse': 0, 'farhadian': 0}; code search `Bonse`=0.
- `lemma` head `0ad2c2673cc5` (tree 38,549 blob paths, `truncated: true`): path hits {'bonse': 1, 'farhadian': 0}; code search `Bonse`=1.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated: true`): path hits {'bonse': 0, 'farhadian': 0}; code search `Bonse`=0.
- `open-math-agents` head `97cc9afcbfb7` (tree 54,967 blob paths, `truncated: true`): path hits {'bonse': 0, 'farhadian': 0}; code search `Bonse`=0.

**External overlaps disclosed (not in Mathlib; no proof text copied):**
- math-proof/lemma Lemma/Nat/BonseInequality.lean (188 lines, 0 banned tokens; MetaMathlibExt.bonse_inequality proves classical Bonse inequality (Nat.nth Prime k)^2 < prod_{i<k} Nat.nth Prime i for 4 < k; links facebookresearch/atlas-lean MathlibExt/NumberTheory/BonseInequality.lean, but atlas-lean head 59c15124e53a tree has 0 bonse path hits and code search Bonse=0). Classical Part 2 only; the 2025 Farhadian-Ponomarenko real-variable generalization is not present. No proof text copied.

## Formal declaration

Locked statement in `Challenge.lean`:

```lean
import Mathlib

/-- **Farhadian–Ponomarenko generalization of Bonse's inequality (2025)**,
    *American Mathematical Monthly* 132(1):14, plus **Bonse's inequality (1907)** for primes.
    (0-indexed: `a 0 = μ` plays the role of `a₁ = μ`, so `∏_{i < n} a i` is `a₁ ⋯ aₙ`
    and `a n` is `a_{n+1}`.) -/
theorem bonse_generalized_and_primes :
    (∀ (μ lam : ℝ), 1 < μ → μ ≤ lam →
      ∀ (a : ℕ → ℝ), a 0 = μ → Monotone a → (∀ i : ℕ, a (i + 1) ≤ lam * a i) →
      ∀ n : ℕ,
        let K : ℝ := 2 + 3 * (Real.log lam / Real.log μ)
        (K ≤ (n : ℝ) → a n ^ 2 ≤ ∏ i ∈ Finset.range n, a i) ∧
        (K < (n : ℝ) → a n ^ 2 < ∏ i ∈ Finset.range n, a i)) ∧
    (∀ n : ℕ, 4 ≤ n →
      (Nat.nth Nat.Prime n) ^ 2 < ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) := by
  sorry
```

The theorem is the locked Challenge statement `bonse_generalized_and_primes`. No helper definition is needed beyond Mathlib's `Nat.nth Nat.Prime`, `Finset.range`, `Real.log`, and product notation.

## Proof method (summary)

defines `bonse_prefix_bound` (inductive prefix product lower bound from `a 0 = μ`), `bonse_product_split` (peeling off the last two factors of `∏_{i<n} a i`), `bonse_step_le` / `bonse_step_lt` (the `lam ^ 3` versus `μ ^ (n - 2)` comparison and the squared-`a n` bound), and `bonse_general_part` (converts `K ≤ n` / `K < n` into `lam ^ 3 ≤ / < μ ^ (n - 2)` via `Real.log_pow` and `Real.log_le_log_iff` / `Real.log_lt_log_iff`); proves `bonse_nth_succ_le_two_mul` from Bertrand's postulate via `Nat.nth_add_one_le_iff`, checks the base cases `n = 4` and `n = 5` directly with `bonse_nth_four_eq_eleven` and the Bertrand bound `p_5 ≤ 22`, derives the prime inequality for `n ≥ 6` from `bonse_general_part` at `μ = lam = 2` (where `K = 5`), records the equality witness at `n = 5, μ = lam = 2` in `bonse_equality_witness`, and assembles `bonse_generalized_and_primes_aux`.

## CI facts

- Certified at commit `3e35be8f0254ff9105e802326b31774a1fa19d9d` by run <https://github.com/dp1x/frontier/actions/runs/52158305804>.
- Reject-sorry smoke run: dispatch 52155575925 (<https://github.com/dp1x/frontier/actions/runs/52155575925>), comparator
  reported `Illegal axiom detected: 'sorryAx'`.
- lake build jobs: 18,258 (build log)
- comparator Solution build jobs: 18,255 (comparator log)
- lean4lean checked declarations: 30,602
- con-leche accepted declarations: 30,601
- con-ron accepted declarations: 30,601
- build log warning lines: 7
- comparator log warning lines: 7
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- Comparator exit 0; all six kernels accepted.
- Warning lines are module-system notices for umbrella `Mathlib` imports
  (`Challenge.lean`, Solution modules, `Solution.lean`), the intentional
  `Challenge.lean` `sorry`, and any linter unused-variable notice; no
  proof-logic warnings or deprecated-lemma warnings.
- Verification was CI-only; no local Lean build is evidence.
- This certification is not independent human review and not a priority claim;
  external overlaps are disclosed above.
