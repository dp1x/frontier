import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Reciprocal conformal factors and spherical scalar curvature

Source: https://mathoverflow.net/questions/488270/about-the-existence-of-a-map-related-to-locally-conformally-flat-manifolds-equip
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

A map to the round sphere is represented by its Euclidean position map of
unit norm. Full rank of its differential is equivalent to being a local
diffeomorphism onto the sphere, and makes the pulled-back metric positive
definite. The input metric is the given developing map's pullback of the
round metric multiplied by the inverse square of ρ. The output map uses
the square of the very same function ρ. Both scalar curvatures are
n(n−1). The question concerns n > 2, as specified after the two-dimensional
case in the source.
-/

namespace OMA.S_mo_488270

open Manifold
open scoped BigOperators ContDiff Manifold

universe u

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Coefficients (n : ℕ) := E n → Matrix (Fin n) (Fin n) ℝ

def coordDeriv {n : ℕ} (i : Fin n) (f : E n → ℝ) (z : E n) : ℝ :=
  fderiv ℝ f z (EuclideanSpace.single i 1)

def christoffel {n : ℕ} (G : Coefficients n) (z : E n) (a i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ b, ((G z)⁻¹) a b *
    (coordDeriv i (fun y => G y j b) z + coordDeriv j (fun y => G y i b) z -
      coordDeriv b (fun y => G y i j) z)

/-- Component a of the curvature tensor applied to coordinate vectors i, j and b. -/
def curvature {n : ℕ} (G : Coefficients n) (z : E n) (a i j b : Fin n) : ℝ :=
  coordDeriv i (fun y => christoffel G y a j b) z -
    coordDeriv j (fun y => christoffel G y a i b) z +
    ∑ d, (christoffel G z a i d * christoffel G z d j b -
      christoffel G z a j d * christoffel G z d i b)

def scalarCurvature {n : ℕ} (G : Coefficients n) (z : E n) : ℝ :=
  ∑ j : Fin n, ∑ b : Fin n, ((G z)⁻¹) j b * (∑ i : Fin n, curvature G z i i j b)

section

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold (𝓡 n) ∞ M]

def IsSphericalLocalDiffeomorphism (f : M → E (n + 1)) : Prop :=
  ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ f ∧
    ∀ p : M, ‖f p‖ = 1 ∧ Function.Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) f p)

def pullbackCoefficients (scale : M → ℝ) (f : M → E (n + 1)) (p : M) :
    Coefficients n :=
  fun z =>
    let c := extChartAt (𝓡 n) p
    let D := fderiv ℝ (f ∘ c.symm) z
    fun i j => scale (c.symm z) *
      inner ℝ (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))

def HasSphericalScalarCurvature (scale : M → ℝ) (f : M → E (n + 1)) : Prop :=
  ∀ p : M, scalarCurvature (pullbackCoefficients scale f p) (extChartAt (𝓡 n) p p) =
    (n : ℝ) * ((n : ℝ) - 1)

end

theorem main :
    ∀ n : ℕ, 2 < n →
    ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M] [SimplyConnectedSpace M],
      ∀ (ρ : M → ℝ) (Φ : M → E (n + 1)),
        ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ → (∀ p, 0 < ρ p) →
        IsSphericalLocalDiffeomorphism Φ →
        HasSphericalScalarCurvature (fun p => ((ρ p) ^ 2)⁻¹) Φ →
        ∃ Ψ : M → E (n + 1), IsSphericalLocalDiffeomorphism Ψ ∧
          HasSphericalScalarCurvature (fun p => (ρ p) ^ 2) Ψ := by
  sorry

end

end OMA.S_mo_488270
