import Mathlib

/-!
The isoperimetric bound for the algebraic volume of a smooth immersed sphere, with the sharp constant 36π as in the edited post. Area and signed volume are written using spherical coordinates.

Source: https://mathoverflow.net/questions/372426
-/

namespace OMA.S_mo_372426

open MeasureTheory
open scoped ContDiff

abbrev Space := Fin 3 → ℝ

/-- Spherical coordinates with the polar angle first. -/
noncomputable def sphericalPoint (θ φ : ℝ) : Space :=
  ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- The oriented area vector for a parameterized surface. -/
noncomputable def areaVector (u : Space → Space) (θ φ : ℝ) : Space :=
  crossProduct (deriv (fun t => u (sphericalPoint t φ)) θ)
    (deriv (fun t => u (sphericalPoint θ t)) φ)

noncomputable def surfaceArea (u : Space → Space) : ℝ :=
  ∫ θ in 0..Real.pi, ∫ φ in 0..(2 * Real.pi),
    let area := areaVector u θ φ
    Real.sqrt (dotProduct area area)

noncomputable def algebraicVolume (u : Space → Space) : ℝ :=
  (1 / 3 : ℝ) * ∫ θ in 0..Real.pi, ∫ φ in 0..(2 * Real.pi),
    dotProduct (u (sphericalPoint θ φ)) (areaVector u θ φ)

theorem main :
    ∀ u : Space → Space, ContDiff ℝ ∞ u →
      (∀ x : Space, dotProduct x x = 1 → ∀ v : Space, dotProduct x v = 0 →
        fderiv ℝ u x v = 0 → v = 0) →
      algebraicVolume u ^ 2 ≤ surfaceArea u ^ 3 / (36 * Real.pi) := by
  sorry

end OMA.S_mo_372426
