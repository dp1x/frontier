import Mathlib

/-!
# Eisenstein series at CM points

Source: https://mathoverflow.net/questions/380325

The post asks for the values of the sums and asserts that for a CM lattice
`L = ℤ τ + ℤ` and an integer `k > 1`, the raw sum
`G_{2k}(L) = ∑_{(m,n) ≠ (0,0)} 1 / (m τ + n)^{2k}` belongs to the ring class
field of the lattice. For a maximal order this is the Hilbert class field.
The author singles out `k = 2` and `k = 3` in the comments.

`PeriodPair` supplies real linear independence of the periods. With second
period `1`, complex multiplication is equivalent to the first period satisfying
a quadratic equation over the integers with nonzero leading coefficient.
The ring class field is realized in `ℂ` as `ℚ(τ, j(τ))`. The lattice sum
`L.G` includes the zero lattice point with term zero in Lean. For `k > 1`,
the other terms are absolutely summable and the integer pairs index them
without repetition.
-/

namespace OMA.S_mo_380325

def HasCM (L : PeriodPair) : Prop :=
  ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℂ) * L.ω₁ ^ 2 + (b : ℂ) * L.ω₁ + (c : ℂ) = 0

noncomputable def latticeJ (L : PeriodPair) : ℂ :=
  1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2)

noncomputable def ringClassField (L : PeriodPair) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {L.ω₁, latticeJ L}

theorem main : ∀ (L : PeriodPair), L.ω₂ = 1 → HasCM L →
    ∀ k : ℕ, 1 < k → L.G (2 * k) ∈ ringClassField L := by
  sorry

end OMA.S_mo_380325
