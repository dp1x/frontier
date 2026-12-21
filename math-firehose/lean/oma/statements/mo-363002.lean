import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.UnitInterval

/-!
# Does a weak rubber-band monotile exist?

This is the weak monotile question from the physics-free formulation in
MathOverflow 363002. We take a tile to be compact and equal to the closure
of its nonempty connected interior.

We identify the plane with ℂ. A placement is a rotation and a translation.
Nonempty compact sets of placements carry the Hausdorff metric, and a partial
tiling is a finite such set in which the placed tiles have disjoint interiors.

The rubber-band length is the perimeter of the convex hull of the union.
Cauchy's perimeter formula expresses it as the integral of projected widths.
The projection extrema are unchanged by taking the convex hull.

https://mathoverflow.net/questions/363002/monotile-that-tiles-when-you-apply-a-rubber-band
https://doi.org/10.1216/rjm/1181069619

Formalized by Codex for Alienchisel.
-/

namespace OMA.S_mo_363002

open Set TopologicalSpace

abbrev Placement := {rotation : ℂ // ‖rotation‖ = 1} × ℂ

abbrev Configuration := NonemptyCompacts Placement

def placedTile (P : Set ℂ) (g : Placement) : Set ℂ :=
  (fun z => (g.1 : ℂ) * z + g.2) '' P

def IsPartialTiling (P : Set ℂ) (T : Configuration) : Prop :=
  (T : Set Placement).Finite ∧
    (T : Set Placement).Pairwise fun g h =>
      Disjoint (interior (placedTile P g)) (interior (placedTile P h))

def coveredRegion (P : Set ℂ) (T : Configuration) : Set ℂ :=
  ⋃ g ∈ (T : Set Placement), placedTile P g

noncomputable def projection (θ : ℝ) (z : ℂ) : ℝ :=
  z.re * Real.cos θ + z.im * Real.sin θ

noncomputable def bandLength (P : Set ℂ) (T : Configuration) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi,
    sSup (projection θ '' coveredRegion P T) - sInf (projection θ '' coveredRegion P T)

def IsStrongJam (P : Set ℂ) (T : Configuration) : Prop :=
  IsPartialTiling P T ∧
    ¬ ∃ path : unitInterval → Configuration,
      Continuous path ∧ path 0 = T ∧ (∀ t, IsPartialTiling P (path t)) ∧
      Antitone (fun t => bandLength P (path t)) ∧ bandLength P (path 1) < bandLength P T

def IsWeakRubberBandMonotile (P : Set ℂ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ R : ℝ, 0 < R ∧
    ∀ T : Configuration, IsStrongJam P T →
      Metric.ball (0 : ℂ) R ⊆ convexHull ℝ (coveredRegion P T) →
      Metric.ball (0 : ℂ) r ⊆ coveredRegion P T

theorem main :
    ∃ P : Set ℂ, IsCompact P ∧ IsConnected (interior P) ∧
      closure (interior P) = P ∧ IsWeakRubberBandMonotile P := by
  sorry

end OMA.S_mo_363002
