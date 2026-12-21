import Mathlib

/-!
# Algebraicity of a ratio of Jacobi theta constants

Source: https://mathoverflow.net/questions/186183
For each positive natural n the nome is q = -exp(-π√n). The fourth
root in theta₂ uses the principal complex logarithm. Each such nome has
the quadratic period ratio 1 + i√n.
-/
namespace OMA.S_mo_186183

noncomputable def theta2 (q : ℂ) : ℂ :=
  2 * q ^ ((1 : ℂ) / 4) * ∑' j : ℕ, q ^ (j * (j + 1))

noncomputable def theta3 (q : ℂ) : ℂ :=
  1 + 2 * ∑' j : ℕ, q ^ ((j + 1) ^ 2)

theorem main :
    ∀ n : ℕ, 0 < n →
      let q : ℂ := (-Real.exp (-Real.pi * Real.sqrt (n : ℝ)) : ℝ)
      theta3 q ≠ 0 ∧ IsAlgebraic ℚ (theta2 q / theta3 q) := by
  sorry

end OMA.S_mo_186183
