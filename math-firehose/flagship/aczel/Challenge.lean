import Mathlib

/-- **Aczél's inequality (1956)** with exact equality characterization in the strict
    interior (`∑ aᵢ² < a₀²`, `∑ bᵢ² < b₀²`). Works for all `n : ℕ` and all signs of `a₀, b₀`. -/
theorem aczel_full {n : ℕ} (a₀ b₀ : ℝ) (a b : Fin n → ℝ)
    (ha : ∑ i : Fin n, a i ^ 2 ≤ a₀ ^ 2)
    (hb : ∑ i : Fin n, b i ^ 2 ≤ b₀ ^ 2) :
    (a₀ ^ 2 - ∑ i : Fin n, a i ^ 2) * (b₀ ^ 2 - ∑ i : Fin n, b i ^ 2) ≤
      (a₀ * b₀ - ∑ i : Fin n, a i * b i) ^ 2 ∧
    (∑ i : Fin n, a i ^ 2 < a₀ ^ 2 → ∑ i : Fin n, b i ^ 2 < b₀ ^ 2 →
      ((a₀ ^ 2 - ∑ i : Fin n, a i ^ 2) * (b₀ ^ 2 - ∑ i : Fin n, b i ^ 2) =
        (a₀ * b₀ - ∑ i : Fin n, a i * b i) ^ 2 ↔
        ∃ c : ℝ, (a₀ = c * b₀ ∧ ∀ i, a i = c * b i) ∨
                 (b₀ = c * a₀ ∧ ∀ i, b i = c * a i))) := by
  sorry
