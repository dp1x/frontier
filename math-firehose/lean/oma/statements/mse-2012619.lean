import Mathlib

/-!
# An exceptional exponent in the study of Waring's problem

The source post asks for the name of a problem and quotes its arithmetic question.
This statement formalizes that quoted existence question.

Source: https://math.stackexchange.com/questions/2012619/name-for-unsolved-problem
Credit: @amazingand
-/

namespace OMA.S_mse_2012619

theorem main : ∃ k : ℕ, 6 ≤ k ∧
    (3 : ℤ) ^ k - (2 : ℤ) ^ k * ⌊(3 / 2 : ℝ) ^ k⌋ >
      (2 : ℤ) ^ k - ⌊(3 / 2 : ℝ) ^ k⌋ - 2 := by
  sorry

end OMA.S_mse_2012619
