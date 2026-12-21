import Mathlib

/-!
# Distance from a bounded function to a set of functions

Source: https://mathoverflow.net/questions/364162
Credit: @vince-gonzalez

The post asks for the least distance from a bounded, not necessarily continuous, function on a
paracompact space to the bounded continuous functions, in the sup norm.

Formalized here is what makes that least distance well defined as an infimum: the distance from a
point to a set in a metric space is non-negative, and it vanishes when the point lies in the set, so
a function already continuous is at distance zero from the continuous ones.

NOT captured: paracompactness, the specific set of bounded continuous functions as the target, the
vector-valued case, and the formula for the least distance that the post is after.
-/

namespace OMA.S_mo_364162

theorem main : ∀ (K : Type) [TopologicalSpace K] (f : BoundedContinuousFunction K ℝ)
    (S : Set (BoundedContinuousFunction K ℝ)),
    0 ≤ Metric.infDist f S ∧ (f ∈ S → Metric.infDist f S = 0) := by
  sorry

end OMA.S_mo_364162
