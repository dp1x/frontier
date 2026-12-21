import Mathlib

/-! Source: https://mathoverflow.net/questions/152938 -/

namespace OMA.S_mo_152938

open MeasureTheory Set
open scoped ENNReal

/-- A smooth one-form on the finite-volume Euclidean interval can satisfy the small-ball estimates with every positive bound and still have infinite L¹ norm. -/
theorem main : ∃ f : ℝ → ℝ, ContDiffOn ℝ ⊤ f (Ioo 0 1) ∧ volume (Ioo (0 : ℝ) 1) < ∞ ∧
    (∀ H : ℝ, 0 < H → ∀ x ∈ Ioo (0 : ℝ) 1, ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ →
      (∫⁻ y in Metric.ball x r ∩ Ioo 0 1, ENNReal.ofReal ‖f y‖) < ENNReal.ofReal H) ∧
    (∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal ‖f y‖) = ∞ := by sorry

end OMA.S_mo_152938
