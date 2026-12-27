import Solution.BrauerOvals.Main

/-- Root-namespace wrapper matching the locked `Challenge.lean` declaration. -/
theorem brauer_ovals_of_cassini {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (hEig : ∃ v : Fin n → ℂ, v ≠ 0 ∧ A.mulVec v = μ • v) :
    ∃ i j : Fin n, i ≠ j ∧
      ‖μ - A i i‖ * ‖μ - A j j‖ ≤ delRowSum A i * delRowSum A j := by
  exact BrauerOvals.brauer_ovals_of_cassini_aux hn A μ hEig
