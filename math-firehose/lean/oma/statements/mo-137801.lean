import Mathlib

/-!
# Hausdorff dimension of intersections and unions

Source: https://mathoverflow.net/questions/137801
Credit: @vince-gonzalez

The post asks which Hausdorff dimensions can occur for the intersection of two Besicovitch-type
sets of reals defined by digit frequencies in base $b$.

Formalized here are the two general bounds that frame such a question for any metric space: the
dimension of an intersection is at most the smaller of the two dimensions, and the dimension of a
union is exactly the larger of the two. The first is the bound an answer about intersections has to
improve on; the second shows the union case is rigid, which is why only intersections are
interesting.

NOT captured: the Besicovitch sets themselves, base-$b$ digit frequencies, the probability vector
and the specific dimensions the post is asking about.
-/

namespace OMA.S_mo_137801

theorem main : ∀ (X : Type) [EMetricSpace X] (s t : Set X),
    dimH (s ∩ t) ≤ min (dimH s) (dimH t) ∧ dimH (s ∪ t) = max (dimH s) (dimH t) := by
  sorry

end OMA.S_mo_137801
