import Mathlib

/-!
# The space of bounded operators: completeness and the operator-norm bound

Source: https://mathoverflow.net/questions/126682
Credit: @vince-gonzalez

The post asks, for separable Banach spaces $X$ and $Y$, when a norm-closed finite-codimensional
subspace of the bounded operators $L(X,Y)$ is itself of a given form.

Formalized here is the ambient object that question is about: when the target is complete, the space
of continuous linear maps is itself complete, so "norm closed" is a meaningful condition on its
subspaces, and every operator satisfies the defining bound of the operator norm.

NOT captured: separability, finite codimension, the closed subspace in question, and the
classification the post asks for.
-/

namespace OMA.S_mo_126682

theorem main : ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
    CompleteSpace (X →L[ℝ] Y) ∧ ∀ (f : X →L[ℝ] Y) (x : X), ‖f x‖ ≤ ‖f‖ * ‖x‖ := by
  sorry

end OMA.S_mo_126682
