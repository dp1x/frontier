import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.MetricSpace.GromovHausdorff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Gromov's compactness theorem for manifolds with boundary

Source: https://mathoverflow.net/questions/212452 (asv)
Credit: @destroy314

The added question asks whether Wong's upper bound on the second fundamental
form can be dropped. Use the Ricci lower bound, and the convention in which
a convex boundary has nonnegative second fundamental form. GHSpace consists
of nonempty compact metric spaces up to isometry.
-/

open scoped Manifold ContDiff Topology
open Filter GromovHausdorff

namespace OMA.S_mo_212452

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

def axis (i : Fin n) : E n := EuclideanSpace.single i 1

def D (s : Set (E n)) (i : Fin n) (u : E n → ℝ) (z : E n) : ℝ :=
  fderivWithin ℝ u s z (axis i)

/-- Christoffel symbols of the Levi-Civita connection in local coordinates. -/
def Γ (s : Set (E n)) (a : E n → Mat n) (k i j : Fin n) (z : E n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin n, (a z)⁻¹ k l *
    (D s i (fun y => a y j l) z + D s j (fun y => a y i l) z - D s l (fun y => a y i j) z)

/-- Ricci tensor with the convention that round spheres have positive Ricci curvature. -/
def ricci (s : Set (E n)) (a : E n → Mat n) (z : E n) : Mat n :=
  fun i j => ∑ k : Fin n, (D s k (Γ s a k i j) z - D s j (Γ s a k i k) z +
    ∑ l : Fin n, (Γ s a k k l z * Γ s a l i j z - Γ s a k j l z * Γ s a l i k z))

def quad (b : Mat n) (v : E n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, b i j * v i * v j

variable [NeZero n] {X : Type*} [MetricSpace X] [ChartedSpace (EuclideanHalfSpace n) X]
  [IsManifold (𝓡∂ n) ∞ X]

abbrev SmoothMetric (m : ℕ) [NeZero m] (M : Type*) [MetricSpace M]
    [ChartedSpace (EuclideanHalfSpace m) M] [IsManifold (𝓡∂ m) ∞ M] :=
  Bundle.ContMDiffRiemannianMetric (𝓡∂ m) ∞ (E m) (TangentSpace (𝓡∂ m) : M → Type)

/-- The given distance is the intrinsic length distance of g. -/
def Compatible (g : SmoothMetric n X) : Prop :=
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡∂ n) : X → Type) := ⟨g.toRiemannianMetric⟩
  IsRiemannianManifold (𝓡∂ n) X

/-- Pull back by the inverse extended chart, differentiating within its domain. -/
def metricInChart (g : SmoothMetric n X) (p : X) (z : E n) : Mat n :=
  let e := extChartAt (𝓡∂ n) p
  let de := mfderivWithin (𝓡 n) (𝓡∂ n) e.symm e.target z
  fun i j => g.inner (e.symm z) (de (axis i)) (de (axis j))

/-- The interior is on the side z₀ > 0. At z₀ = 0 the outward unit normal is
-grad z₀ / √g⁰⁰, so ⟨∇ᵥν,v⟩ is Γ⁰(v,v) / √g⁰⁰ for v tangent to the boundary. -/
def LowerBounds (g : SmoothMetric n X) (r b : ℝ) : Prop :=
  ∀ p : X,
    let e := extChartAt (𝓡∂ n) p
    let z := e p
    let a := metricInChart g p
    (∀ v : E n, r * quad (a z) v ≤ quad (ricci e.target a z) v) ∧
    (z 0 = 0 → ∀ v : E n, v 0 = 0 →
      b * quad (a z) v ≤ quad (fun i j => Γ e.target a 0 i j z) v / Real.sqrt ((a z)⁻¹ 0 0))

def Admissible (m : ℕ) [NeZero m] (diam r b : ℝ) (Y : GHSpace) : Prop :=
  (∀ x y : Y.Rep, dist x y ≤ diam) ∧
  ∃ (_ : ChartedSpace (EuclideanHalfSpace m) Y.Rep) (_ : IsManifold (𝓡∂ m) ∞ Y.Rep)
    (g : SmoothMetric m Y.Rep), Compatible g ∧ LowerBounds g r b

theorem main :
    ∀ (m : ℕ) [NeZero m] (diam r b : ℝ) (A : ℕ → GHSpace),
      (∀ i, Admissible m diam r b (A i)) →
      ∃ (f : ℕ → ℕ) (Y : GHSpace), StrictMono f ∧ Tendsto (A ∘ f) atTop (𝓝 Y) := by
  sorry

end

end OMA.S_mo_212452
