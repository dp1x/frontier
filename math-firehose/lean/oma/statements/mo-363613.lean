import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Contractible

/-!
# Infinite-dimensional torsion-free groups of type F∞ that exclude Thompson's F

Source: https://mathoverflow.net/questions/363613/infinite-dimensional-torsion-free-f-infty-group-not-containing-f
See also Kourovka Notebook, Problem 21.140:
https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/11/21tkt.pdf#page=200
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

The question asks for a torsion-free group of type F∞ and infinite integral
cohomological dimension that has no subgroup isomorphic to Thompson's F.
-/

namespace OMA.S_mo_363613

open Topology

noncomputable section

/-- The finite presentation of Thompson's group F in Cannon, Floyd and Parry,
Introductory notes on Richard Thompson's groups, §3. -/
def thompsonRelators : Set (FreeGroup (Fin 2)) :=
  let x₀ := FreeGroup.of (0 : Fin 2)
  let x₁ := FreeGroup.of (1 : Fin 2)
  let comm := fun a b : FreeGroup (Fin 2) => a * b * a⁻¹ * b⁻¹
  {comm (x₀ * x₁⁻¹) (x₀⁻¹ * x₁ * x₀),
   comm (x₀ * x₁⁻¹) (x₀⁻¹ ^ 2 * x₁ * x₀ ^ 2)}

abbrev ThompsonF := PresentedGroup thompsonRelators

/-- Integral cohomological dimension is the projective dimension of the
trivial module over the integral group ring. -/
def integralCohomologicalDimension (G : Type) [Group G] : WithBot ℕ∞ :=
  CategoryTheory.projectiveDimension
    (ModuleCat.of (MonoidAlgebra ℤ G) (Representation.trivial ℤ G ℤ).asModule)

/-- A group has type F∞ when it has a CW classifying space with finitely
many cells in each dimension. -/
def HasTypeFInfinity (G : Type) [Group G] : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
    (_ : CWComplex (Set.univ : Set X)),
    PathConnectedSpace X ∧
    (∀ n : ℕ, Finite (Topology.CWComplex.cell (Set.univ : Set X) n)) ∧
    (∃ x : X, Nonempty (FundamentalGroup X x ≃* G)) ∧
    ∃ (E : Type) (_ : TopologicalSpace E),
      ContractibleSpace E ∧
      ∃ p : E → X, IsCoveringMap p ∧ Function.Surjective p

theorem main :
    ∃ (G : Type) (_ : Group G),
      integralCohomologicalDimension G = (⊤ : ℕ∞) ∧
      IsMulTorsionFree G ∧ HasTypeFInfinity G ∧
      ¬ ∃ embedding : ThompsonF →* G, Function.Injective embedding := by
  sorry

end

end OMA.S_mo_363613
