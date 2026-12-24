import Solution.AztecDiamond.Main

/-- Root-namespace wrapper matching the locked `Challenge.lean` declaration. -/
theorem aztec_diamond_count (n : ℕ) :
    Nat.card (DominoTiling n) = 2 ^ (n * (n + 1) / 2) := by
  exact AztecDiamond.aztec_diamond_count n
