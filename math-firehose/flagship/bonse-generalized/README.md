# Farhadian–Ponomarenko generalization of Bonse's inequality and Bonse's inequality

Flagship Lean project certifying the locked Challenge statement for Farhadian–Ponomarenko generalization of Bonse's inequality and Bonse's inequality
(`bonse_generalized_and_primes`) with Lean 4.36.0 / Mathlib v4.36.0 on GitHub Actions
`ubuntu-latest`. Verification is CI-only under repository policy; no local Lean
compilation is evidence.

## Locked challenge (`Challenge.lean`)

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

## Proof architecture

All Solution modules are below 300 lines (zero `sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, or
`decide := true`):

- `Solution/Bonse/General.lean` (175 lines): defines `bonse_prefix_bound` (inductive prefix product lower bound from `a 0 = μ`), `bonse_product_split` (peeling off the last two factors of `∏_{i<n} a i`), `bonse_step_le` / `bonse_step_lt` (the `lam ^ 3` versus `μ ^ (n - 2)` comparison and the squared-`a n` bound), and `bonse_general_part` (converts `K ≤ n` / `K < n` into `lam ^ 3 ≤ / < μ ^ (n - 2)` via `Real.log_pow` and `Real.log_le_log_iff` / `Real.log_lt_log_iff`).
- `Solution/Bonse/Main.lean` (126 lines): proves `bonse_nth_succ_le_two_mul` from Bertrand's postulate via `Nat.nth_add_one_le_iff`, checks the base cases `n = 4` and `n = 5` directly with `bonse_nth_four_eq_eleven` and the Bertrand bound `p_5 ≤ 22`, derives the prime inequality for `n ≥ 6` from `bonse_general_part` at `μ = lam = 2` (where `K = 5`), records the equality witness at `n = 5, μ = lam = 2` in `bonse_equality_witness`, and assembles `bonse_generalized_and_primes_aux`.
- `Solution.lean` (13 lines): root-namespace wrapper matching `Challenge.lean`.

The theorem is the locked Challenge statement `bonse_generalized_and_primes`. No helper definition is needed beyond Mathlib's `Nat.nth Nat.Prime`, `Finset.range`, `Real.log`, and product notation.

## CI certification

Run <https://github.com/dp1x/frontier/actions/runs/52158305804> certifies commit
`3e35be8f0254ff9105e802326b31774a1fa19d9d` on `feat/math-firehose`:

- lake build jobs: 18,258 (build log)
- comparator Solution build jobs: 18,255 (comparator log)
- lean4lean checked declarations: 30,602
- con-leche accepted declarations: 30,601
- con-ron accepted declarations: 30,601
- build log warning lines: 7
- comparator log warning lines: 7
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- all six kernels accept: Lean paranoid, `lean4lean`, `nanoda`, `con-leche`
  (`--verified`), `con-ron` (`--verified`), and Lean default;
- no `sorryAx` or introduced axioms; warning lines are module-system notices
  for the umbrella `Mathlib` imports (`Challenge.lean`, the Solution modules,
  `Solution.lean`), the intentional `Challenge.lean` `sorry` declaration, and
  any linter unused-variable notice (build/comparator logs each have
  7 and 7 warning lines respectively; no
  proof-logic warnings or deprecated-lemma warnings).

## Reproducing

Local Lean/Lake compilation is intentionally not run in this workspace.
Trigger CI with:

```bash
gh workflow run flagship-bonse-generalized.yml --ref feat/math-firehose -f expect=accept
```

The reject-sorry smoke test is dispatch 52155575925 (<https://github.com/dp1x/frontier/actions/runs/52155575925>): the
comparator rejected the sorry-stubbed solution with
`Illegal axiom detected: 'sorryAx'`.

## Live absence gate (2026-12-27T18:51:33Z)

Checked six repositories with the GitHub recursive tree API (recording each
`truncated` flag) plus targeted code search `repo:<owner>/<repo> <keyword>`
(recording result truncation flags), `docs/1000.yaml` at `v4.36.0` and
`master`, and open `mathlib4` PR/issue searches. Absence in truncated
retrievals is not proof of absence. No complete proof of the locked statement
or open `mathlib4` PR was found in `mathlib4`; open PR/issue queries were
`4` (all zero: `true`).

- `mathlib4` head `6da0f12ac0af` (tree 9,597 blob paths, `truncated: false`): path hits {'bonse': 0, 'farhadian': 0}; code search `Bonse`=0, `Farhadian`=0.
- `TauCeti` head `47b8dff129a7` (tree 53,037 blob paths, `truncated: true`): path hits {'bonse': 0, 'farhadian': 0}; code search `Bonse`=0.
- `lean-pool` head `ac8ee5c36e28` (tree 54,316 blob paths, `truncated: true`): path hits {'bonse': 0, 'farhadian': 0}; code search `Bonse`=0.
- `lemma` head `0ad2c2673cc5` (tree 38,549 blob paths, `truncated: true`): path hits {'bonse': 1, 'farhadian': 0}; code search `Bonse`=1.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated: true`): path hits {'bonse': 0, 'farhadian': 0}; code search `Bonse`=0.
- `open-math-agents` head `97cc9afcbfb7` (tree 54,967 blob paths, `truncated: true`): path hits {'bonse': 0, 'farhadian': 0}; code search `Bonse`=0.

- `docs/1000.yaml` matches at `v4.36.0` and `master`: (none); none is the
  target theorem.
- **External overlaps disclosed (not in Mathlib; no proof text copied):**
- math-proof/lemma Lemma/Nat/BonseInequality.lean (188 lines, 0 banned tokens; MetaMathlibExt.bonse_inequality proves classical Bonse inequality (Nat.nth Prime k)^2 < prod_{i<k} Nat.nth Prime i for 4 < k; links facebookresearch/atlas-lean MathlibExt/NumberTheory/BonseInequality.lean, but atlas-lean head 59c15124e53a tree has 0 bonse path hits and code search Bonse=0). Classical Part 2 only; the 2025 Farhadian-Ponomarenko real-variable generalization is not present. No proof text copied.

This certification is of the locked Challenge statements via our own Solution;
it is not a claim of novelty or priority, and the external overlaps above
substantially predate this work.

## References

- The project brief attributes the theorem to the named author/year in the
  Challenge docstring; bibliographic details were not independently verified in
  this workspace.
