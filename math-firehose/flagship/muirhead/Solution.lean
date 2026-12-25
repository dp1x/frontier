import Solution.Muirhead.Main

/-- Root-namespace wrapper matching the locked `Challenge.lean` declaration. -/
theorem muirhead_full {n : ℕ} (q p : Fin n → ℝ) :
    ((∀ z : Fin n → ℝ, (∀ i, 0 < z i) → symmMean z q ≤ symmMean z p) ↔ Majorizes q p) ∧
    (Majorizes q p → ∀ z : Fin n → ℝ, (∀ i, 0 < z i) →
      (symmMean z q = symmMean z p ↔ PermEq q p ∨ ∀ i j, z i = z j)) := by
  exact Muirhead.muirhead_full q p
