import Mathlib

/-!
# Do factorials stay more than $n$ away from perfect powers?

Source: https://arxiv.org/html/2610.25661v1#S1.Thmtheorem1
Credit: @nullspace-83

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_factorial_separation_from_perfect_powers

-- definitions the statement needs (no sorry, no axiom)

theorem main :
    ∀ n m k : ℕ, 8 ≤ n → 2 ≤ m → 2 ≤ k →
      (n : ℤ) < |(Nat.factorial n : ℤ) - (m : ℤ) ^ k| := by
  sorry

end OMA.S_factorial_separation_from_perfect_powers

