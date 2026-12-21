import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# A convex realization of the spherical orbifold with three order-two points

Source: https://mathoverflow.net/questions/425709.
Formalization: accorneroluca, with Codex (gpt-6).

The target orbifold is the quotient of the round unit sphere by the four
diagonal rotations with determinant one. In particular its cone angles are π
and its three cone points are mutually at distance π/2. The distance on the
realized surface is its intrinsic path distance. This states the existence
part of the source; an explicit Euclidean parametrization is also requested.
-/

namespace OMA.S_mo_425709

open Set
open scoped ENNReal

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev UnitSphere := {x : Space // ‖x‖ = 1}

noncomputable def quotientAngle (x y : UnitSphere) : ℝ :=
  let a := x.val 0 * y.val 0
  let b := x.val 1 * y.val 1
  let c := x.val 2 * y.val 2
  Real.arccos (max (max (a+b+c) (a-b-c)) (max (-a+b-c) (-a-b+c)))

noncomputable def surfaceEDist (S : Set Space) (x y : Space) : ℝ≥0∞ :=
  sInf {r | ∃ f : ℝ → Space, ContinuousOn f (Icc 0 1) ∧ f 0 = x ∧ f 1 = y ∧
    MapsTo f (Icc 0 1) S ∧ eVariationOn f (Icc 0 1) = r}

theorem main : ∃ K : Set Space, IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
    ∃ f : UnitSphere → Space, Continuous f ∧ range f = frontier K ∧
      ∀ x y, surfaceEDist (frontier K) (f x) (f y) = ENNReal.ofReal (quotientAngle x y) := by
  sorry

end OMA.S_mo_425709
