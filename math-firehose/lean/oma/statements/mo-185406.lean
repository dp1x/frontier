import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
A boundary obstruction on [0,π], with the Neumann spectral definition:
cos(nx) has eigenvalue n², so the square root multiplies its coefficient
by n. The smooth function x is in the form domain H¹. We show that
even the positive-frequency coefficients of its image do not admit a
C² representative up to the boundary. In particular, the square root
cannot be an operator in a boundary calculus requiring smooth-to-smooth
mapping on the closed interval (e.g. the usual transmission condition).
This does not preclude an interior pseudodifferential description.
-/
namespace OMA.S_mo_185406

open Real

noncomputable def coeff (f : ℝ → ℝ) (n : ℕ) :=
  ∫ x in (0 : ℝ)..π, f x * cos (n * x)

theorem main :
    ¬ ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧
      ∀ n : ℕ, 0 < n → coeff g n = (n : ℝ) * coeff (fun x => x) n := by
  sorry

end OMA.S_mo_185406
