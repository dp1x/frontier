import Mathlib

/-!
# Lih-Wang half-segment permanent convexity inequality

Source: https://yair-lavi.com/mincs-list/conjecture-34/
Credit: @JieMing-0625

Formalization of the Lih-Wang half-segment permanent convexity conjecture for
doubly stochastic matrices: for every `n ≥ 1`, every real doubly stochastic
matrix `A`, and every `α ∈ [1/2, 1]`, the permanent is convex along the
segment from the uniform matrix `J_n` to `A`.

The theorem body is left as `sorry`; this file only states the problem.

-/

namespace OMA.S_minc_lih_wang_permanent_convexity_inequality

open Matrix

/-- The `n × n` uniform matrix with every entry equal to `1 / n`. -/
noncomputable def J (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun _ _ => (1 : ℝ) / (n : ℝ)

/-- Real doubly stochastic matrices: nonnegative entries and all row and column
sums equal to `1`. -/
def IsDoublyStochastic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧
    (∀ i, ∑ j, A i j = 1) ∧
    (∀ j, ∑ i, A i j = 1)

/-- Lih-Wang half-segment permanent convexity inequality. -/
theorem main :
    ∀ (n : ℕ) (_ : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ),
      IsDoublyStochastic A →
      ∀ α : ℝ, (1 / 2 : ℝ) ≤ α → α ≤ 1 →
        Matrix.permanent (α • J n + (1 - α) • A) ≤
          α * Matrix.permanent (J n) + (1 - α) * Matrix.permanent A := by
  sorry

end OMA.S_minc_lih_wang_permanent_convexity_inequality
