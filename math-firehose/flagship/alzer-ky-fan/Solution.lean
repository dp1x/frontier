import Solution.Alzer.Main

/-- Root-namespace wrapper matching the locked `Challenge.lean` declaration. -/
theorem alzer_ky_fan {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i : Fin n, 0 < x i ∧ x i ≤ 1 / 2) :
    let y : Fin n → ℝ := fun i => 1 - x i
    akA y - akG y ≤ akA x - akG x ∧
    (akA y - akG y = akA x - akG x ↔ ∀ i j : Fin n, x i = x j) := by
  exact Alzer.alzer_ky_fan_aux hn x hx
