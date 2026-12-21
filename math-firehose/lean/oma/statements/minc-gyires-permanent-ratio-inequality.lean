import Mathlib

/-!
# Gyires's permanent ratio inequality for doubly stochastic matrices

Source: https://yair-lavi.com/mincs-list/conjecture-20/
Credit: @JieMing-0625

For an integer n ≥ 1, let Ω_n be the set of all n × n real matrices with nonnegative entries
whose every row sum and every column sum equals 1, and let J_n be the uniform matrix with all
entries 1/n. For any n × n matrix M, per(M) = ∑_{σ ∈ S_n} ∏_{i=1}^n M_{i,σ(i)}.
The conjecture states that for every n ≥ 1 and A ∈ Ω_n,
  4 per(A)^2 ≥ (n! / n^n) (per(A Aᵀ) + per(Aᵀ A) + 2 per(A²)),
with equality if and only if A = J_n.
-/

namespace OMA.S_minc_gyires_permanent_ratio_inequality

theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) ℝ),
    (∀ i j, 0 ≤ A i j) → (∀ i, ∑ j, A i j = 1) → (∀ j, ∑ i, A i j = 1) →
    4 * (Matrix.permanent A) ^ 2 ≥
      ((Nat.factorial n : ℝ) / (n : ℝ) ^ n) *
        (Matrix.permanent (A * A.transpose) + Matrix.permanent (A.transpose * A) +
          2 * Matrix.permanent (A * A)) ∧
    (4 * (Matrix.permanent A) ^ 2 =
      ((Nat.factorial n : ℝ) / (n : ℝ) ^ n) *
        (Matrix.permanent (A * A.transpose) + Matrix.permanent (A.transpose * A) +
          2 * Matrix.permanent (A * A)) ↔
      A = fun _ _ => (n : ℝ)⁻¹) := by
  sorry

end OMA.S_minc_gyires_permanent_ratio_inequality
