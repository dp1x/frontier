import Mathlib

/-!
# A smooth patch for a bi-Lipschitz extension of sphere data

MathOverflow question 440895 by Piotr Hajlasz
https://mathoverflow.net/questions/440895

The domain is the closed Euclidean unit ball in positive dimension,
with its subtype metric. A bi-Lipschitz map has both a Lipschitz bound
and an antilipschitz bound. Agreement is on the unit sphere. The patch
is a nonempty open subset of the interior, and the restriction on that
patch is a smooth bijection to an open set with smooth inverse, encoded
by an `OpenPartialHomeomorph`. The author reports finding a proof of
the existence assertion in the literature.
-/

namespace OMA.S_mo_440895

open scoped NNReal ContDiff

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev ClosedUnitBall (n : ℕ) := Metric.closedBall (0 : Euclidean n) 1

def IsBiLipschitz {n : ℕ} (f : ClosedUnitBall n → Euclidean n) : Prop :=
  ∃ K L : ℝ≥0, LipschitzWith K f ∧ AntilipschitzWith L f

def HasSmoothPatch {n : ℕ} (g : ClosedUnitBall n → Euclidean n) : Prop :=
  ∃ e : OpenPartialHomeomorph (Euclidean n) (Euclidean n),
    e.source.Nonempty ∧ e.source ⊆ Metric.ball (0 : Euclidean n) 1 ∧
    ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
    ∀ x : ClosedUnitBall n, (x : Euclidean n) ∈ e.source → e x = g x

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (f : ClosedUnitBall n → Euclidean n), IsBiLipschitz f →
      ∃ g : ClosedUnitBall n → Euclidean n, IsBiLipschitz g ∧
        (∀ x : ClosedUnitBall n, ‖(x : Euclidean n)‖ = 1 → g x = f x) ∧
        HasSmoothPatch g := by
  sorry

end OMA.S_mo_440895
