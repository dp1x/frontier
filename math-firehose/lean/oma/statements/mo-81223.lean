import Mathlib

/-!
# The defining inequality of a convex function

Source: https://mathoverflow.net/questions/81223
Credit: @vince-gonzalez

The post asks what is known about minimizing a convex, not necessarily linear, function subject to
simple matrix equality constraints.

Formalized here is the property of the objective that such minimization relies on: a function convex
on a set satisfies the chord inequality, its value at a convex combination of two points of the set
being at most the same combination of its values. This is what makes a local minimum global and the
feasible problem well behaved.

NOT captured: the matrix constraints, the trace objective of the example, existence of a minimiser,
and the algorithmic question the post is asking.
-/

namespace OMA.S_mo_81223

theorem main : ∀ (f : ℝ → ℝ) (s : Set ℝ), ConvexOn ℝ s f →
    ∀ x ∈ s, ∀ y ∈ s, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) ≤ a • f x + b • f y := by
  sorry

end OMA.S_mo_81223
