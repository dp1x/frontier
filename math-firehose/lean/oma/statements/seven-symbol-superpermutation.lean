import Mathlib

/-!
# Minimum length of a seven-symbol superpermutation (the Haruhi problem)

Problem: https://lefttosolve.com/p/seven-symbol-superpermutation
Source: https://groups.google.com/g/superpermutators/c/D5sKkV2jBuc
Credit: @nahrun1682
-/

namespace OMA.S_seven_symbol_superpermutation

/-- Every ordering of the symbols `0, …, 6` occurs as a contiguous block in `w`.
Blocks may overlap and an ordering may occur more than once. -/
def IsSuperpermutation (w : List (Fin 7)) : Prop :=
  ∀ σ : Equiv.Perm (Fin 7), List.ofFn σ <:+: w

/-- Is 5905 the least length attained by a seven-symbol superpermutation? -/
theorem main :
    IsLeast {n : ℕ | ∃ w : List (Fin 7), IsSuperpermutation w ∧ w.length = n} 5905 := by
  sorry

end OMA.S_seven_symbol_superpermutation
