import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Hausdorff codimensions for diagonal divergence and singular matrices

MathOverflow 382189
https://mathoverflow.net/questions/382189

For the lattice-space side, take the preimage in the determinant-one
matrices. The quotient by the integer special linear group is a smooth
covering, so Hausdorff dimension is unchanged on passing to a full
preimage, by countably many locally bi-Lipschitz charts.

Mahler's compactness criterion expresses divergence as the eventual
existence of arbitrarily short nonzero lattice vectors. For the
conventions for the flow and successive minima, see Das, Fishman, Simmons,
and Urbański, https://arxiv.org/abs/1704.05277, Theorem 1.2. Use sup norms
on the finite coordinate spaces.

Formalized by Codex for Alienchisel.
-/

namespace OMA.S_mo_382189

open scoped ENNReal Matrix.Norms.Elementwise

abbrev LatticeIndex (m n : ℕ) := Fin m ⊕ Fin n

/-- Coordinatewise inclusion of integer vectors into real vectors. -/
noncomputable def realVector {ι : Type} (v : ι → ℤ) : ι → ℝ :=
  fun i => (v i : ℝ)

def singularMatrices (m n : ℕ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {A | ∀ ε : ℝ, 0 < ε → ∃ Q₀ : ℝ, 1 ≤ Q₀ ∧
    ∀ Q : ℝ, Q₀ ≤ Q →
      ∃ (p : Fin m → ℤ) (q : Fin n → ℤ), q ≠ 0 ∧
        ‖realVector q‖ ≤ Q ∧
        ‖A.mulVec (realVector q) + realVector p‖ ≤ ε * Q ^ (-(n : ℝ) / (m : ℝ))}

/-- Entries of the diagonal flow in the expanding and contracting blocks. -/
noncomputable def flowWeight (m n : ℕ) (t : ℝ) : LatticeIndex m n → ℝ
  | .inl _ => Real.exp (t / (m : ℝ))
  | .inr _ => Real.exp (-t / (n : ℝ))

def divergentLifts (m n : ℕ) : Set (Matrix (LatticeIndex m n) (LatticeIndex m n) ℝ) :=
  {B | B.det = 1 ∧ ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧
    ∀ t : ℝ, T ≤ t → ∃ v : LatticeIndex m n → ℤ, v ≠ 0 ∧
      ‖fun i => flowWeight m n t i * B.mulVec (realVector v) i‖ < ε}

theorem main : ∀ (m n : ℕ), 0 < m → 0 < n →
    dimH {B : Matrix (LatticeIndex m n) (LatticeIndex m n) ℝ | B.det = 1} -
      dimH (divergentLifts m n) =
    (m : ℝ≥0∞) * (n : ℝ≥0∞) - dimH (singularMatrices m n) := by
  sorry

end OMA.S_mo_382189
