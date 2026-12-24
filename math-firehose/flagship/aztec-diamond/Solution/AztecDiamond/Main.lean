import Solution.AztecDiamond.Arrows

/-- **Aztec diamond theorem** (temporary probe). -/
theorem aztec_diamond_count (n : ℕ) :
    Nat.card (DominoTiling n) = 2 ^ (n * (n + 1) / 2) := by
  sorry
