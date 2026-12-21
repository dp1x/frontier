import Solution.Frobenius.Geometry

namespace Frobenius

variable {D : Type*} [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D]

/-- F20 -/
theorem triple_product_sq {k : ℕ} {e : Fin k → D} (h3 : 3 ≤ k)
    (h : ∀ i j, B (e i) (e j) = if i = j then (1 : ℝ) else 0) :
    (e ⟨0, by omega⟩ * e ⟨1, by omega⟩ * e ⟨2, by omega⟩) ^ 2 = 1 := by sorry

/-- F21 -/
theorem sq_eq_one_eq_pm_one {u : D} (h : u * u = 1) : u = 1 ∨ u = -1 := by
  have h' : (u - 1) * (u + 1) = 0 := by
    have h2 : (u - 1) * (u + 1) = u * u - 1 := by noncomm_ring
    rw [h2, h, sub_self]
  rcases mul_eq_zero.mp h' with h1 | h1
  · left
    exact sub_eq_zero.mp h1
  · right
    calc
      u = u + 1 - 1 := by noncomm_ring
      _ = 0 - 1 := by rw [h1]
      _ = -1 := by noncomm_ring

/-- F22 -/
theorem finrank_generating_le_two (W : Submodule ℝ D) (hW : W ≤ LinearMap.ker (traceForm (D := D)))
    (hgen : Algebra.adjoin ℝ (W : Set D) = ⊤)
    (hmin : ∀ W' : Submodule ℝ D, W' < W → Algebra.adjoin ℝ (W' : Set D) ≠ ⊤) :
    Module.finrank ℝ W ≤ 2 := by sorry

/-- F23 -/
theorem case_finrank_zero (W : Submodule ℝ D) (hW : W ≤ LinearMap.ker (traceForm (D := D)))
    (hgen : Algebra.adjoin ℝ (W : Set D) = ⊤) (h0 : Module.finrank ℝ W = 0) :
    Nonempty (D ≃+* ℝ) := by sorry

/-- F24 -/
theorem case_finrank_one (W : Submodule ℝ D) (hW : W ≤ LinearMap.ker (traceForm (D := D)))
    (hgen : Algebra.adjoin ℝ (W : Set D) = ⊤) (h1 : Module.finrank ℝ W = 1) :
    Nonempty (D ≃+* ℂ) := by sorry

/-- F25 -/
theorem case_finrank_two (W : Submodule ℝ D) (hW : W ≤ LinearMap.ker (traceForm (D := D)))
    (hgen : Algebra.adjoin ℝ (W : Set D) = ⊤) (h2 : Module.finrank ℝ W = 2) :
    Nonempty (D ≃+* Quaternion ℝ) := by sorry

end Frobenius
