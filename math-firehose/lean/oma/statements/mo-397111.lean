import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.Submersion
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.Algebra.Module.Alternating.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Small deformations of a Fujiki class C manifold with trivial canonical bundle

Source: https://mathoverflow.net/questions/397111/stability-of-ricci-flat-fujiki-class-mathcal-c-by-small-deformations
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

This is the question about a trivial holomorphic canonical bundle. The
central hypothesis is expressed by a nowhere-zero holomorphic top form.
Class C is expressed by a modification from a compact Kähler manifold.
The modification is a proper holomorphic map that is biholomorphic over
an open dense set with dense preimage. The fibres have their induced
complex manifold structures.

Small deformations here are fibres in a neighborhood of the marked point
of a proper holomorphic submersion. This also covers the germ of the
Kuranishi family, whose base is smooth under the central hypotheses by
the generalized Tian–Todorov theorem for manifolds satisfying the
∂∂̄ lemma (Anthes–Cattaneo–Rollenske–Tomassini, arXiv:1711.05107,
Theorem 3.3).
-/

namespace OMA.S_mo_397111

open Bundle Manifold Set
open scoped ContDiff Manifold

universe u v w

noncomputable section

abbrev Coordinates (n : ℕ) := EuclideanSpace ℂ (Fin n)
abbrev realModel (n : ℕ) := modelWithCornersSelf ℝ (Coordinates n)
abbrev complexModel (n : ℕ) := modelWithCornersSelf ℂ (Coordinates n)

section Kahler

variable {n : ℕ} {Y : Type w} [TopologicalSpace Y] [ChartedSpace (Coordinates n) Y]
  [IsManifold (realModel n) ∞ Y]

abbrev SmoothMetric :=
  ContMDiffRiemannianMetric (realModel n) ∞ (Coordinates n)
    (TangentSpace (realModel n) (M := Y))

def metricInChart (g : SmoothMetric (n := n) (Y := Y)) (p : Y) (z a b : Coordinates n) : ℝ :=
  let inv := (chartAt (Coordinates n) p).symm
  let D := mfderiv (realModel n) (realModel n) inv z
  g.inner (inv z) (D a) (D b)

def kahlerForm (g : SmoothMetric (n := n) (Y := Y)) (p : Y) (z a b : Coordinates n) : ℝ :=
  metricInChart g p z (Complex.I • a) b

/-- Hermitian invariance and vanishing exterior derivative of the associated
form, evaluated on constant tangent vectors in each coordinate chart. -/
def IsKahlerMetric (g : SmoothMetric (n := n) (Y := Y)) : Prop :=
  ∀ (p : Y) (z : Coordinates n), z ∈ (chartAt (Coordinates n) p).target →
    ∀ a b c : Coordinates n,
      metricInChart g p z (Complex.I • a) (Complex.I • b) = metricInChart g p z a b ∧
      fderiv ℝ (fun t => kahlerForm g p t b c) z a +
        fderiv ℝ (fun t => kahlerForm g p t c a) z b +
        fderiv ℝ (fun t => kahlerForm g p t a b) z c = 0

end Kahler

section CentralFibre

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates n) X]
  [IsManifold (complexModel n) ω X]

abbrev TopForm (n : ℕ) (X : Type u) [TopologicalSpace X] [ChartedSpace (Coordinates n) X] :=
  (x : X) → ContinuousAlternatingMap ℂ (TangentSpace (complexModel n) x) ℂ (Fin n)

def topFormCoefficient (η : TopForm n X) (p : X) (z : Coordinates n) : ℂ :=
  let inv := (chartAt (Coordinates n) p).symm
  let D := mfderiv (complexModel n) (complexModel n) inv z
  η (inv z) (fun j => D (EuclideanSpace.single j 1))

def HasTrivialCanonicalBundle (n : ℕ) (X : Type u) [TopologicalSpace X]
    [ChartedSpace (Coordinates n) X] [IsManifold (complexModel n) ω X] : Prop :=
  ∃ η : TopForm n X,
    (∀ x, η x ≠ 0) ∧
      ∀ p : X, ContDiffOn ℂ ω (topFormCoefficient η p) (chartAt (Coordinates n) p).target

def IsFujiki (n : ℕ) (X : Type u) [TopologicalSpace X]
    [ChartedSpace (Coordinates n) X] [IsManifold (complexModel n) ω X] : Prop :=
  ∃ (Y : Type w) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
    (_ : ChartedSpace (Coordinates n) Y) (_ : IsManifold (realModel n) ∞ Y)
    (_ : IsManifold (complexModel n) ω Y) (g : SmoothMetric (n := n) (Y := Y)) (f : Y → X),
    IsKahlerMetric g ∧ IsProperMap f ∧ Function.Surjective f ∧
      ContMDiff (complexModel n) (complexModel n) ω f ∧
      ∃ U : Set X, IsOpen U ∧ Dense U ∧ Dense (f ⁻¹' U) ∧
        Set.BijOn f (f ⁻¹' U) U ∧
        ∀ y : Y, f y ∈ U → Function.Bijective (mfderiv (complexModel n) (complexModel n) f y)

end CentralFibre

abbrev Fibre {B : Type v} {T : Type u} (f : T → B) (b : B) := {t : T // f t = b}

variable {n m : ℕ} {B : Type v} {T : Type u} [TopologicalSpace B] [TopologicalSpace T]
  [ChartedSpace (Coordinates m) B] [ChartedSpace (Coordinates (n + m)) T]
  [IsManifold (complexModel m) ω B] [IsManifold (complexModel (n + m)) ω T]

def HasInducedFibreCharts (f : T → B) (A : ∀ b : B, ChartedSpace (Coordinates n) (Fibre f b)) : Prop :=
  ∀ b : B, letI := A b
    IsManifold (complexModel n) ω (Fibre f b) ∧
      IsSmoothEmbedding (complexModel n) (complexModel (n + m)) ω
        (Subtype.val : Fibre f b → T)

def centralFibreHasTrivialCanonicalBundle (f : T → B)
    (A : ∀ b : B, ChartedSpace (Coordinates n) (Fibre f b)) (b : B)
    (h : HasInducedFibreCharts (m := m) f A) : Prop :=
  letI := A b
  letI := (h b).1
  HasTrivialCanonicalBundle n (Fibre f b)

def fibreIsFujiki (f : T → B) (A : ∀ b : B, ChartedSpace (Coordinates n) (Fibre f b)) (b : B)
    (h : HasInducedFibreCharts (m := m) f A) : Prop :=
  letI := A b
  letI := (h b).1
  IsFujiki.{u, w} n (Fibre f b)

theorem main :
    ∀ (n m : ℕ) (B : Type v) (T : Type u) [TopologicalSpace B] [TopologicalSpace T]
      [T2Space B] [T2Space T] [ChartedSpace (Coordinates m) B]
      [ChartedSpace (Coordinates (n + m)) T] [IsManifold (complexModel m) ω B]
      [IsManifold (complexModel (n + m)) ω T] (f : T → B) (b₀ : B)
      (A : ∀ b : B, ChartedSpace (Coordinates n) (Fibre f b))
      (h : HasInducedFibreCharts (m := m) f A),
      IsProperMap f → Function.Surjective f →
      IsSubmersion (complexModel (n + m)) (complexModel m) ω f →
      centralFibreHasTrivialCanonicalBundle f A b₀ h → fibreIsFujiki.{u, v, w} f A b₀ h →
      ∃ U : Set B, IsOpen U ∧ b₀ ∈ U ∧ ∀ b ∈ U, fibreIsFujiki.{u, v, w} f A b h := by
  sorry

end

end OMA.S_mo_397111
