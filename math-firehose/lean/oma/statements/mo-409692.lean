import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Topology.UnitInterval

/-!
# Isotoping a diffeomorphism to fix an embedded three-manifold

Anubhav Mukherjee, MathOverflow 409692
https://mathoverflow.net/questions/409692

Use compact smooth manifolds without boundary. Orientability is expressed
by integral top homology isomorphic to ℤ on every connected component.
No orientation choice enters the conclusion.

The ambient smooth isotopy may move the embedded submanifold, as clarified
in the original discussion. The isotopy is written on the whole real time
axis with its two prescribed slices at 0 and 1. A smooth isotopy defined
on the closed unit interval can be put in that form by a smooth time
reparametrization constant before 0 and after 1.

Formalized by Codex for Alienchisel.
-/

namespace OMA.S_mo_409692

open CategoryTheory AlgebraicTopology Manifold
open scoped Manifold ContDiff

abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable abbrev euclideanModel (n : ℕ) := 𝓘(ℝ, Eucl n)

noncomputable def integralHomology (n : ℕ) (M : Type) [TopologicalSpace M] :
    ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M)

/-- For a closed n-manifold, this expresses orientability componentwise. -/
def Orientable (n : ℕ) (M : Type) [TopologicalSpace M] : Prop :=
  ∀ x : M, Nonempty (integralHomology n ↥(connectedComponent x) ≅ ModuleCat.of ℤ ℤ)

def TopologicallyIsotopic {M : Type} [TopologicalSpace M] (f g : M ≃ₜ M) : Prop :=
  ∃ H : unitInterval → M ≃ₜ M, H 0 = f ∧ H 1 = g ∧
    Continuous (fun z : unitInterval × M => H z.1 z.2) ∧
    Continuous (fun z : unitInterval × M => (H z.1).symm z.2)

abbrev Diff4 (X : Type) [TopologicalSpace X] [ChartedSpace (Eucl 4) X] :=
  X ≃ₘ⟮euclideanModel 4, euclideanModel 4⟯ X

def SmoothlyIsotopic {X : Type} [TopologicalSpace X] [ChartedSpace (Eucl 4) X]
    (f g : Diff4 X) : Prop :=
  ∃ H : ℝ → Diff4 X, H 0 = f ∧ H 1 = g ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (euclideanModel 4)) (euclideanModel 4) ∞
      (fun z : ℝ × X => H z.1 z.2) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (euclideanModel 4)) (euclideanModel 4) ∞
      (fun z : ℝ × X => (H z.1).symm z.2)

theorem main : ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [SecondCountableTopology X] [SecondCountableTopology Y]
    [CompactSpace X] [CompactSpace Y] [ChartedSpace (Eucl 4) X] [ChartedSpace (Eucl 3) Y]
    [IsManifold (euclideanModel 4) ∞ X] [IsManifold (euclideanModel 3) ∞ Y],
    Orientable 4 X → Orientable 3 Y →
    ∀ (e : Y → X), IsSmoothEmbedding (euclideanModel 3) (euclideanModel 4) ∞ e →
    ∀ f : Diff4 X, f '' Set.range e = Set.range e →
      TopologicallyIsotopic f.toHomeomorph (Homeomorph.refl X) →
      ∃ g : Diff4 X, SmoothlyIsotopic f g ∧ ∀ y : Y, g (e y) = e y := by
  sorry

end OMA.S_mo_409692
