import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Maximum symmetry metric on an irreducible compact symmetric space

Source: https://mathoverflow.net/questions/433914/maximum-symmetry-metric-on-irreducible-compact-symmetric-space
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

The question asks for uniqueness up to isometry and positive constant scaling
among all smooth Riemannian metrics with maximal isometry-group dimension.
The symmetric metric supplies the hypothesis on the underlying manifold.
Its irreducibility means that there is no local Riemannian product decomposition
into positive-dimensional factors. The Myers–Steenrod theorem identifies the
full isometry-group dimension with the largest dimension of a compact Lie
group acting smoothly, faithfully and isometrically.
-/

namespace OMA.S_mo_433914

open Bundle Manifold Set
open scoped ContDiff Manifold

universe u v

noncomputable section

abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M]

abbrev SmoothMetric (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M] :=
  ContMDiffRiemannianMetric (𝓡 n) ∞ (Coordinates n) (TangentSpace (𝓡 n) (M := M))

def IsScaledPullback (g h : SmoothMetric n M) (F : M → M) (c : ℝ) : Prop :=
  ∀ (x : M) (v w : TangentSpace (𝓡 n) x),
    let D := mfderiv (𝓡 n) (𝓡 n) F x
    h.inner x v w = c * g.inner (F x) (D v) (D w)

def IsSymmetric (g : SmoothMetric n M) : Prop :=
  ∀ x : M, ∃ s : Diffeomorph (𝓡 n) (𝓡 n) M M ∞,
    Function.Involutive s ∧ s x = x ∧ IsScaledPullback g g s 1 ∧
    ∀ v : TangentSpace (𝓡 n) x, mfderiv (𝓡 n) (𝓡 n) s x v = -v

/-- A product chart expresses the metric as the sum of two forms, each
depending only on its own coordinate. The factors are positive definite
and smooth because the chart is a local diffeomorphism and the metric is
positive definite and smooth. -/
def HasLocalProduct (g : SmoothMetric n M) : Prop :=
  ∃ (a b : ℕ) (U : Set (Coordinates a)) (V : Set (Coordinates b))
      (e : OpenPartialHomeomorph (Coordinates a × Coordinates b) M)
      (g₁ : Coordinates a → LinearMap.BilinForm ℝ (Coordinates a))
      (g₂ : Coordinates b → LinearMap.BilinForm ℝ (Coordinates b)),
    0 < a ∧ 0 < b ∧ U.Nonempty ∧ V.Nonempty ∧ e.source = U ×ˢ V ∧
    ContMDiffOn ((𝓡 a).prod (𝓡 b)) (𝓡 n) ∞ e e.source ∧
    ContMDiffOn (𝓡 n) ((𝓡 a).prod (𝓡 b)) ∞ e.symm e.target ∧
    ∀ z ∈ e.source, ∀ v w : Coordinates a × Coordinates b,
      let D := mfderiv ((𝓡 a).prod (𝓡 b)) (𝓡 n) e z
      g.inner (e z) (D v) (D w) = g₁ z.1 v.1 w.1 + g₂ z.2 v.2 w.2

def AdmitsIsometryAction (g : SmoothMetric n M) (d : ℕ) : Prop :=
  ∃ (G : Type v) (_ : Group G) (_ : TopologicalSpace G) (_ : T2Space G)
      (_ : CompactSpace G) (_ : ChartedSpace (Coordinates d) G)
      (_ : IsManifold (𝓡 d) ∞ G) (_ : LieGroup (𝓡 d) ∞ G)
      (action : MulAction G M),
    letI := action
    FaithfulSMul G M ∧
    ContMDiff ((𝓡 d).prod (𝓡 n)) (𝓡 n) ∞ (fun p : G × M => p.1 • p.2) ∧
    ∀ k : G, IsScaledPullback g g (fun x : M => k • x) 1

def symmetryDimension (g : SmoothMetric n M) : ℕ :=
  sSup { d | AdmitsIsometryAction.{u, u} g d }

def MaximizesSymmetry (g : SmoothMetric n M) : Prop :=
  ∀ h : SmoothMetric n M, symmetryDimension h ≤ symmetryDimension g

theorem main :
    ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ConnectedSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M],
      (∃ g₀ : SmoothMetric n M, IsSymmetric g₀ ∧ ¬ HasLocalProduct g₀) →
      ∃ g : SmoothMetric n M,
        MaximizesSymmetry g ∧
        ∀ h : SmoothMetric n M, MaximizesSymmetry h →
          ∃ (F : Diffeomorph (𝓡 n) (𝓡 n) M M ∞) (c : ℝ),
            0 < c ∧ IsScaledPullback g h F c := by
  sorry

end

end OMA.S_mo_433914
