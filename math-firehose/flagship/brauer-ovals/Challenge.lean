import Mathlib

/-- Deleted absolute row sum `R_i(A) = ∑_{j ≠ i} ‖A i j‖`. -/
noncomputable def delRowSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ‖A i j‖

/-- **Brauer's ovals of Cassini theorem (1947).** For any `n × n` complex matrix with
    `n ≥ 2` and any eigenvalue `μ` of `A`, there exist distinct indices `i ≠ j` such that
    `‖μ - A i i‖ * ‖μ - A j j‖ ≤ delRowSum A i * delRowSum A j`. -/
theorem brauer_ovals_of_cassini {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (hEig : ∃ v : Fin n → ℂ, v ≠ 0 ∧ A.mulVec v = μ • v) :
    ∃ i j : Fin n, i ≠ j ∧
      ‖μ - A i i‖ * ‖μ - A j j‖ ≤ delRowSum A i * delRowSum A j := by
  sorry
