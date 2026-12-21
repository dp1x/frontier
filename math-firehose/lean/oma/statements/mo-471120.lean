import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Are there isospectrally equivalent exotic spheres?

Source: https://mathoverflow.net/questions/471120/are-there-isospectrally-equivalent-exotic-spheres
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

The existence question asks for two distinct smooth types of exotic sphere
whose Laplace–Beltrami operators on functions have identical spectra.
The multiplicity is the dimension of the smooth eigenspace.
-/

namespace OMA.S_mo_471120

open Bundle Manifold
open scoped BigOperators ContDiff Manifold

noncomputable section

abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev UnitSphere (n : ℕ) := Metric.sphere (0 : Coordinates (n + 1)) 1

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M]

abbrev SmoothMetric (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M] :=
  ContMDiffRiemannianMetric (𝓡 n) ∞ (Coordinates n) (TangentSpace (𝓡 n) (M := M))

def IsExoticSphere (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] : Prop :=
  Nonempty (M ≃ₜ UnitSphere n) ∧ ¬ Nonempty (Diffeomorph (𝓡 n) (𝓡 n) M (UnitSphere n) ∞)

/-- The matrix of the Riemannian metric in the coordinates of the chart at `x`. -/
def metricMatrix (g : SmoothMetric n M) (x : M) (z : Coordinates n) :
    Matrix (Fin n) (Fin n) ℝ :=
  let χ := (chartAt (Coordinates n) x).symm
  let D := mfderiv (𝓡 n) (𝓡 n) χ z
  fun i j => g.inner (χ z) (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))

/-- The nonnegative Laplace–Beltrami operator, evaluated in the chart at `x`. -/
def laplace (g : SmoothMetric n M) (f : M → ℝ) (x : M) : ℝ :=
  let χ := chartAt (Coordinates n) x
  let G := metricMatrix g x
  let density := fun z => Real.sqrt (G z).det
  let coordinateDerivative := fun (a : Coordinates n → ℝ) (i : Fin n) (z : Coordinates n) =>
    fderiv ℝ a z (EuclideanSpace.single i 1)
  let flux := fun (i : Fin n) z =>
    density z * ∑ j : Fin n, ((G z)⁻¹) i j * coordinateDerivative (f ∘ χ.symm) j z
  let divergence := ∑ i : Fin n, coordinateDerivative (flux i) i (χ x)
  (-divergence) / density (χ x)

def eigenvalueMultiplicity (g : SmoothMetric n M) (eigenvalue : ℝ) : Cardinal :=
  Module.rank ℝ (Submodule.span ℝ
    {f : M → ℝ | ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ x, laplace g f x = eigenvalue * f x})

theorem main :
    ∃ (n : ℕ) (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
      (_ : ChartedSpace (Coordinates n) X) (_ : ChartedSpace (Coordinates n) Y)
      (_ : IsManifold (𝓡 n) ∞ X) (_ : IsManifold (𝓡 n) ∞ Y)
      (g : SmoothMetric n X) (h : SmoothMetric n Y),
      IsExoticSphere n X ∧ IsExoticSphere n Y ∧
      (¬ Nonempty (Diffeomorph (𝓡 n) (𝓡 n) X Y ∞)) ∧
      ∀ eigenvalue : ℝ, eigenvalueMultiplicity g eigenvalue = eigenvalueMultiplicity h eigenvalue := by
  sorry

end

end OMA.S_mo_471120
