import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.MetricSpace.GromovHausdorff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Gromov-Hausdorff convergence without Lipschitz convergence

Source: https://mathoverflow.net/questions/133389 (Raphael Hochard)
Credit: @destroy314

Use the question's formulation in terms of diffeomorphisms whose Lipschitz
constants in both directions approach one. The members of the sequence and
the limit are compact manifolds without boundary of the same dimension.
Only the sequence is required to satisfy the stated lower Ricci bound.
-/

open scoped Manifold ContDiff Topology
open Filter GromovHausdorff

namespace OMA.S_mo_133389

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

def axis (i : Fin n) : E n := EuclideanSpace.single i 1

def D (i : Fin n) (u : E n → ℝ) (z : E n) : ℝ :=
  fderiv ℝ u z (axis i)

/-- Christoffel symbols of the Levi-Civita connection in local coordinates. -/
def Γ (a : E n → Mat n) (k i j : Fin n) (z : E n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin n, (a z)⁻¹ k l *
    (D i (fun y => a y j l) z + D j (fun y => a y i l) z - D l (fun y => a y i j) z)

/-- Ricci tensor with the convention that round spheres have positive Ricci curvature. -/
def ricci (a : E n → Mat n) (z : E n) : Mat n :=
  fun i j => ∑ k : Fin n, (D k (Γ a k i j) z - D j (Γ a k i k) z +
    ∑ l : Fin n, (Γ a k k l z * Γ a l i j z - Γ a k j l z * Γ a l i k z))

def quad (b : Mat n) (v : E n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, b i j * v i * v j

variable {X : Type*} [MetricSpace X] [ChartedSpace (E n) X] [IsManifold (𝓡 n) ∞ X]

abbrev SmoothMetric (m : ℕ) (M : Type*) [MetricSpace M]
    [ChartedSpace (E m) M] [IsManifold (𝓡 m) ∞ M] :=
  Bundle.ContMDiffRiemannianMetric (𝓡 m) ∞ (E m) (TangentSpace (𝓡 m) : M → Type)

/-- Use the intrinsic distance of the specified smooth Riemannian metric. -/
def Compatible (g : SmoothMetric n X) : Prop :=
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : X → Type) := ⟨g.toRiemannianMetric⟩
  IsRiemannianManifold (𝓡 n) X

def metricInChart (g : SmoothMetric n X) (p : X) (z : E n) : Mat n :=
  let e := (chartAt (E n) p).symm
  let de := mfderiv (𝓡 n) (𝓡 n) e z
  fun i j => g.inner (e z) (de (axis i)) (de (axis j))

def RicciLowerBound (g : SmoothMetric n X) : Prop :=
  ∀ p : X, ∀ v : E n,
    let a := metricInChart g p
    let z := chartAt (E n) p p
    (-((n : ℝ) - 1)) * quad (a z) v ≤ quad (ricci a z) v

/-- Each direction has Lipschitz constant at most 1 + ε. -/
def NearIsometry {Y : Type*} [MetricSpace Y] (ε : ℝ) (f : X → Y) : Prop :=
  ∀ x y : X, dist (f x) (f y) ≤ (1 + ε) * dist x y ∧
    dist x y ≤ (1 + ε) * dist (f x) (f y)

/-- GHSpace represents nonempty compact metric spaces up to isometry. -/
theorem main :
    ∃ (m : ℕ) (A : ℕ → GHSpace) (B : GHSpace)
      (_ : ChartedSpace (E m) B.Rep) (_ : IsManifold (𝓡 m) ∞ B.Rep)
      (g : SmoothMetric m B.Rep)
      (_ : ∀ i, ChartedSpace (E m) (A i).Rep) (_ : ∀ i, IsManifold (𝓡 m) ∞ (A i).Rep)
      (h : ∀ i, SmoothMetric m (A i).Rep),
      0 < m ∧ Compatible g ∧ (∀ i, Compatible (h i) ∧ RicciLowerBound (h i)) ∧
      Tendsto A atTop (𝓝 B) ∧
      ¬ (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∃ f : Diffeomorph (𝓡 m) (𝓡 m) (A i).Rep B.Rep ∞, NearIsometry ε f) := by
  sorry

end

end OMA.S_mo_133389
