import Solution.AztecDiamond.Arrows

namespace AztecDiamond

/-- **Aztec diamond theorem**. The number of domino tilings of the order-`n`
Aztec diamond is `2 ^ (n * (n + 1) / 2)`. -/
theorem aztec_diamond_count (n : ℕ) :
    Nat.card (DominoTiling n) = 2 ^ (n * (n + 1) / 2) := by
  induction n with
  | zero => simpa using card_dominoTiling_zero
  | succ n ih =>
      rw [card_dominoTiling_succ_eq n, ih, ← pow_add]
      congr 1
      exact exponent_step n

end AztecDiamond
