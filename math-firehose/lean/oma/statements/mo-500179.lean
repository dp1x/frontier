import Mathlib

/-!
# Analyticity of s-harmonic functions

[MathOverflow question 500179](https://mathoverflow.net/questions/500179)
asks about interior analyticity on the open unit ball. We use the very weak
formulation with the usual weighted integrability on the whole space.
Analyticity then means existence of a representative equal almost everywhere
on the ball. The symmetric second difference defines the fractional Laplacian
on test functions up to a nonzero constant, which cancels in the zero equation.
-/

namespace OMA.S_mo_500179

open Filter MeasureTheory
open scoped ContDiff

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def testKernel {n : ℕ} (s : ℝ) (φ : Space n → ℝ)
    (x y : Space n) : ℝ :=
  (2 * φ x - φ (x + y) - φ (x - y)) / ‖y‖ ^ ((n : ℝ) + 2 * s)

noncomputable def testFractionalLaplacian {n : ℕ} (s : ℝ) (φ : Space n → ℝ)
    (x : Space n) : ℝ :=
  ∫ y, testKernel s φ x y

/-- In positive dimension the value of the test kernel at zero is irrelevant
to its integral. The integrability clauses ensure the weak equation uses
finite integrals. -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ (s : ℝ), 0 < s → s < 1 →
    ∀ (u : Space n → ℝ),
    Integrable (fun x => u x / (1 + ‖x‖ ^ ((n : ℝ) + 2 * s))) →
    (∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : Space n) 1 →
      (∀ x : Space n, Integrable (testKernel s φ x)) ∧
        Integrable (fun x => u x * testFractionalLaplacian s φ x) ∧
        (∫ x, u x * testFractionalLaplacian s φ x) = 0) →
    ∃ v : Space n → ℝ, AnalyticOnNhd ℝ v (Metric.ball (0 : Space n) 1) ∧
      u =ᵐ[volume.restrict (Metric.ball (0 : Space n) 1)] v := by
  sorry

end OMA.S_mo_500179
