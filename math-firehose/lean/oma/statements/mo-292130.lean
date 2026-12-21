import Mathlib

/-!
The requested leading asymptotic and error order for prime elements in the archimedean box. Mitsui's prime-element theorem gives the coefficient w/(d h R) for the box over all real signs and complex arguments.

Source: https://mathoverflow.net/questions/292130
Reference: https://arxiv.org/abs/2209.11816
-/

namespace OMA.S_mo_292130

open scoped NumberField

noncomputable def primeElementCount (K : Type) [Field K] [NumberField K] (X : ℝ) : ℕ :=
  {a : 𝓞 K | Prime a ∧ ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (a : K)‖ ≤ X}.ncard

noncomputable def leadingCoefficient (K : Type) [Field K] [NumberField K] : ℝ :=
  (NumberField.Units.torsionOrder K : ℝ) /
    ((Module.finrank ℚ K : ℝ) * (NumberField.classNumber K : ℝ) * NumberField.Units.regulator K)

theorem main :
    ∀ (K : Type) [Field K] [NumberField K], ∃ C X₀ : ℝ, 0 < C ∧ 1 < X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        |(primeElementCount K X : ℝ) - leadingCoefficient K * X ^ Module.finrank ℚ K / Real.log X| ≤
          C * X ^ Module.finrank ℚ K / (Real.log X) ^ 2 := by
  sorry

end OMA.S_mo_292130
