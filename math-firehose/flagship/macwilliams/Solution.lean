import Solution.MacWilliams.Main

/-- Root-namespace wrapper matching the locked `Challenge.lean` declaration. -/
theorem macwilliams_identity
    {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (x y : ℂ) :
    weightEnum (dualCode C) x y =
      (Nat.card C : ℂ)⁻¹ *
        weightEnum C (x + ((Fintype.card F : ℂ) - 1) * y) (x - y) := by
  exact MacWilliams.macwilliams_identity C x y
