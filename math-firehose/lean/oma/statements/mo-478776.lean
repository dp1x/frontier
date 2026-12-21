import Mathlib

/-!
# Nonorientable 3-manifolds with a prescribed orientation double cover

Source: https://mathoverflow.net/questions/478776
Credit: @sturdy4days

For a compact connected manifold, orientability is detected by its top relative
integral homology. A boundary collar identifies this group with the top homology
of the space obtained by collapsing the boundary. For an empty boundary the
quotient identifies no distinct points.
-/

namespace OMA.S_mo_478776

open AlgebraicTopology CategoryTheory

universe u

/-- Compact connected topological 3-manifold, allowing boundary. -/
def IsManifold3 (X : TopCat.{u}) : Prop :=
  T2Space X ∧ SecondCountableTopology X ∧ CompactSpace X ∧ ConnectedSpace X ∧
    Nonempty (ChartedSpace (EuclideanHalfSpace 3) X)

/-- The boundary consists of points without a chart onto an open subset of Euclidean 3-space. -/
def manifoldBoundary (X : TopCat.{u}) : Set X :=
  {x | ¬ ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)), x ∈ e.source}

/-- Collapse all boundary points to a single point, with the quotient topology. -/
abbrev BoundaryQuotient (X : TopCat.{u}) :=
  Quot (fun x y : X => x ∈ manifoldBoundary X ∧ y ∈ manifoldBoundary X)

/-- For compact connected 3-manifolds, the integral relative fundamental class
exists precisely when the third relative homology is isomorphic to the integers. -/
def IsOrientable (X : TopCat.{u}) : Prop :=
  let Z := AddCommGrpCat.of (ULift.{u} ℤ)
  let homology := (singularHomologyFunctor AddCommGrpCat.{u} 3).obj Z
  Nonempty (homology.obj (TopCat.of (BoundaryQuotient X)) ≅ Z)

/-- Every boundary component is a torus and its inclusion induces an injection
on fundamental groups. This condition also holds when the boundary is empty. -/
def HasIncompressibleTorusBoundary (X : TopCat.{u}) : Prop :=
  ∀ b : manifoldBoundary X,
    let C := ↥(connectedComponent b)
    let incl : C(C, X) := ⟨fun x => x.val.val, continuous_subtype_val.comp continuous_subtype_val⟩
    Nonempty (C ≃ₜ Circle × Circle) ∧ ∀ c : C, Function.Injective (FundamentalGroup.map incl c)

/-- A connected orientable two-sheeted cover of a connected nonorientable manifold
is its orientation cover. Using `M` itself as the total space permits any chosen
homeomorphism from the prescribed space to that cover. -/
def IsNonorientableBaseOf (M N : TopCat.{u}) : Prop :=
  IsManifold3 N ∧ ¬ IsOrientable N ∧
    ∃ p : C(M, N), IsCoveringMap p ∧ ∀ n : N, Nonempty (↥(p ⁻¹' {n}) ≃ Fin 2)

/-- Is there a finite list, up to homeomorphism, of exactly the nonorientable
3-manifolds whose orientation double cover is the given `M`? -/
theorem main :
    ∀ M : TopCat.{u}, IsManifold3 M → IsOrientable M → HasIncompressibleTorusBoundary M →
      ∃ (k : ℕ) (N : Fin k → TopCat.{u}),
        (∀ i j, Nonempty (N i ≃ₜ N j) → i = j) ∧
        ∀ X : TopCat.{u}, IsNonorientableBaseOf M X ↔ ∃ i, Nonempty (X ≃ₜ N i) := by
  sorry

end OMA.S_mo_478776
