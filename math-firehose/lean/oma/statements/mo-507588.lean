import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# An isometry bound for nonorientable closed surfaces

The surfaces are compact connected smooth Riemannian manifolds modeled on the
real plane. The plane model specifies that they have empty boundary. Among
closed connected surfaces, the nonorientable surface of genus `g` is recognized
by the abelianization of its fundamental group, which is the product of a free
abelian group of rank `g - 1` and a cyclic group of order two.

The bound is the Hurwitz bound for the orientable double cover of genus
`g - 1`, using the orientation-preserving lift of an isometry. The statement
counts all distance-preserving bijections of the original surface and includes
finiteness explicitly.

Source question on [MathOverflow](https://mathoverflow.net/questions/507588).
-/

namespace OMA.S_mo_507588

open Bundle
open scoped ContDiff Manifold

universe u

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable abbrev surfaceModel := modelWithCornersSelf ℝ Plane

theorem main :
    ∀ (M : Type u) [MetricSpace M] [ChartedSpace Plane M] [IsManifold surfaceModel ∞ M]
      [RiemannianBundle (fun x : M => TangentSpace surfaceModel x)]
      [IsContMDiffRiemannianBundle surfaceModel ∞ Plane (fun x : M => TangentSpace surfaceModel x)]
      [IsRiemannianManifold surfaceModel M] [CompactSpace M] [ConnectedSpace M]
      [SecondCountableTopology M] (base : M) (g : ℕ),
      2 < g →
      Nonempty (Abelianization (FundamentalGroup M base) ≃*
        (Multiplicative (Fin (g - 1) → ℤ) × Multiplicative (ZMod 2))) →
      Finite (M ≃ᵢ M) ∧ Nat.card (M ≃ᵢ M) ≤ 84 * (g - 2) := by
  sorry

end OMA.S_mo_507588
