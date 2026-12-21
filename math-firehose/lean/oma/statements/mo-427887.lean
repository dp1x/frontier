import Mathlib

/-!
# Sparsity under addition: the support of a sum

Source: https://mathoverflow.net/questions/427887
Credit: @vince-gonzalez

The post asks for the minimax estimation rate of an $s$-sparse vector in $d$ dimensions under a
norm constraint, where sparsity means at most $s$ non-zero coordinates.

Formalized here is the structural fact any such analysis uses: the support of a sum of two vectors is
contained in the union of their supports, so adding an $s$-sparse vector to an $s'$-sparse one gives
a vector that is at worst $(s+s')$-sparse. This is what keeps the sparse classes closed enough for a
minimax argument to be set up over them.

NOT captured: the estimation problem, the noise model, the norm constraint, and the minimax rate
the post asks for.
-/

namespace OMA.S_mo_427887

theorem main : ∀ (d : ℕ) (v w : Fin d → ℝ),
    (Function.support (v + w)) ⊆ Function.support v ∪ Function.support w := by
  sorry

end OMA.S_mo_427887
