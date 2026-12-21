import Mathlib

/-!
# The graph Laplacian is symmetric and positive semidefinite

Source: https://mathoverflow.net/questions/176735
Credit: @vince-gonzalez

The post recalls the Cheeger inequality bounding the second smallest eigenvalue of the normalized
Laplacian by the isoperimetric ratio, and asks for a counterpart for the maximal eigenvalue.

Formalized here is what makes that spectrum something to bound: the Laplacian matrix of a finite
graph is symmetric and positive semidefinite. Symmetry gives real eigenvalues that can be ordered
at all, and positive semidefiniteness puts them above zero, so that speaking of a second smallest
and a largest eigenvalue, as both Cheeger inequalities do, is meaningful.

NOT captured: the normalized Laplacian `I - D^(-1/2) A D^(-1/2)`, the eigenvalue `λ₂`, volumes and
boundaries of vertex sets, the isoperimetric ratio `Φ_G`, Cheeger's inequality itself, and the
maximal-eigenvalue variant the post asks for.
-/

namespace OMA.S_mo_176735

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (G.lapMatrix ℝ).IsSymm ∧ (G.lapMatrix ℝ).PosSemidef := by
  sorry

end OMA.S_mo_176735
