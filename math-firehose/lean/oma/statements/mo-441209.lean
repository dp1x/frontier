import Mathlib

/-!
# A hereditarily Lindelöf space of density continuum under the failure of CH

Source: https://mathoverflow.net/questions/441209

The affirmative existence assertion in the post asks for a regular
Hausdorff space under the negation of CH whose subspaces are Lindelöf
and whose least cardinality of a dense subset is the continuum.
-/

namespace OMA.S_mo_441209

open scoped Cardinal

theorem main :
    Cardinal.continuum ≠ Cardinal.aleph 1 →
      ∃ (X : Type) (_ : TopologicalSpace X),
        T3Space X ∧
          (∀ S : Set X, LindelofSpace S) ∧
          (∃ D : Set X, Dense D ∧ Cardinal.mk D = Cardinal.continuum) ∧
          ∀ D : Set X, Dense D → Cardinal.continuum ≤ Cardinal.mk D := by
  sorry

end OMA.S_mo_441209
