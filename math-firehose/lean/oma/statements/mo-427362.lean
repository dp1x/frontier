import Mathlib

/-!
# Finitely presented groups as fundamental groups of compact 4-dimensional submanifolds of ℝ⁴

Source https://mathoverflow.net/questions/427362.

The question: is every finitely presented group the fundamental group of a
compact four-dimensional smooth submanifold of ℝ⁴?

Modelling choices:
* A compact four-dimensional smooth submanifold of ℝ⁴ is a compact subset S of
  Euclidean four-space, with its subspace topology, carrying a smooth atlas
  modelled on the closed Euclidean half-space (so boundary is allowed, as it must
  be for a nonempty compact codimension-zero submanifold), for which the
  inclusion into ℝ⁴ is smooth with injective manifold derivative at every point.
  The inclusion is a topological embedding of the subspace S, so it is a smooth
  embedding.
* The fundamental group is Mathlib's `FundamentalGroup` at a point of S, and the
  realization is a group isomorphism with the given group.
* S is required to be path connected. This loses nothing: a component of a
  compact manifold is open and closed, hence again a compact submanifold, and
  the fundamental group at a point only depends on its path component.
-/

namespace OMA.S_mo_427362

open scoped Manifold ContDiff

abbrev E4 := EuclideanSpace ℝ (Fin 4)

def IsEmbeddedFourManifold (S : Set E4) : Prop :=
  ∃ atlas : ChartedSpace (EuclideanHalfSpace 4) S,
    letI := atlas
    IsManifold (𝓡∂ 4) ∞ S ∧
      ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (Subtype.val : S → E4) ∧
      ∀ p : S, Function.Injective (mfderiv (𝓡∂ 4) (𝓡 4) (Subtype.val : S → E4) p)

theorem main :
    ∀ (G : Type*) [Group G], Group.IsFinitelyPresented G →
      ∃ (S : Set E4) (x : S), IsCompact S ∧ IsPathConnected S ∧
        IsEmbeddedFourManifold S ∧ Nonempty (FundamentalGroup S x ≃* G) := by
  sorry

end OMA.S_mo_427362
