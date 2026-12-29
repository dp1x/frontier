import Solution.Seiffert.Main

/-- Root-namespace wrapper matching the locked `Challenge.lean` declaration. -/
theorem seiffert_mean_chain {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    smG a b < smL a b ∧
    smL a b < smP a b ∧
    smP a b < smA a b ∧
    smA a b < smT a b ∧
    smT a b < smQ a b := by
  exact Seiffert.seiffert_mean_chain_aux ha hab
