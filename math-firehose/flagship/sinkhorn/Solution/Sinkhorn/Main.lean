import Mathlib

/-- Smoke-test stub: same statement as `Challenge.lean`, to be replaced by the proof. -/
theorem sinkhorn {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 < A i j) :
    ∃ (r s : Fin n → ℝ), (∀ i, 0 < r i) ∧ (∀ j, 0 < s j) ∧
      (Matrix.diagonal r * A * Matrix.diagonal s ∈ doublyStochastic ℝ (Fin n)) ∧
      (∀ r' s' : Fin n → ℝ, (∀ i, 0 < r' i) → (∀ j, 0 < s' j) →
        Matrix.diagonal r' * A * Matrix.diagonal s' ∈ doublyStochastic ℝ (Fin n) →
        ∃ c : ℝ, 0 < c ∧ (∀ i, r' i = c * r i) ∧ (∀ j, s' j = c⁻¹ * s j)) := by
  sorry
