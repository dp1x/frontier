import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.UnitInterval

/-!
# The annulus between nearby nested hypersurfaces

John Samples, MathOverflow 500633
https://mathoverflow.net/questions/500633

This states the question about the region between the two hypersurfaces.
The outer embedding is the central slice of a fixed bicollar. Use the
image of the interval of collar coordinates (-ε, ε) for its ε-collar.
The inner embedding is smooth and lies on the bounded side of the outer
one. The distance condition compares corresponding parameter points.

The bounded sides are bounded connected components of the complements.
The product in the conclusion uses the parameter manifold, which is
homeomorphic to the outer hypersurface by the central collar map.

Formalized by Codex for Alienchisel.
-/

namespace OMA.S_mo_500633

open Manifold
open scoped Manifold ContDiff

abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Ambient (n : ℕ) := Eucl (n + 1)
noncomputable abbrev euclideanModel (n : ℕ) := 𝓘(ℝ, Eucl n)

/-- A bounded connected component of the complement of an embedded image. -/
def BoundedSide {n : ℕ} {N : Type} (f : N → Ambient n) (U : Set (Ambient n)) : Prop :=
  (∃ R : ℝ, U ⊆ Metric.ball 0 R) ∧
    ∃ x ∈ (Set.range f)ᶜ, U = connectedComponentIn (Set.range f)ᶜ x

theorem main : ∀ (n : ℕ) (N : Type) [TopologicalSpace N] [T2Space N]
    [SecondCountableTopology N] [CompactSpace N] [ConnectedSpace N]
    [ChartedSpace (Eucl n) N] [IsManifold (euclideanModel n) ∞ N]
    (collar : OpenPartialHomeomorph (N × ℝ) (Ambient n)),
    Set.univ ×ˢ Set.Icc (-1 : ℝ) 1 ⊆ collar.source →
    ∀ U : Set (Ambient n), BoundedSide (fun x : N => collar (x, 0)) U →
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ g : N → Ambient n, IsSmoothEmbedding (euclideanModel n) (euclideanModel (n + 1)) ∞ g →
        Set.range g ⊆ U →
        Set.range g ⊆ collar '' (Set.univ ×ˢ Set.Ioo (-ε) ε) →
        (∀ x : N, dist (collar (x, 0)) (g x) < ε) →
        ∀ V : Set (Ambient n), BoundedSide g V →
          Nonempty (↥(closure U \ V) ≃ₜ (N × unitInterval)) := by
  sorry

end OMA.S_mo_500633
