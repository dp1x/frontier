import Mathlib

/-- **Discrete reverse Cauchy–Schwarz suite:**
    1. Diaz–Metcalf (1963) inequality with exact equality characterization.
    2. Pólya–Szegő (1925) inequality.
    3. Kantorovich (1948) discrete inequality (weighted).
    4. Schweitzer (1914) inequality.
    5. Cassels (1951) weighted reverse Cauchy–Schwarz inequality. -/
theorem reverse_cauchy_schwarz_suite :
    (∀ {n : ℕ} (m M : ℝ) (a b : Fin n → ℝ),
      (∀ i : Fin n, 0 ≤ (b i - m * a i) * (M * a i - b i)) →
      (∑ i : Fin n, b i ^ 2) + m * M * (∑ i : Fin n, a i ^ 2) ≤
        (m + M) * (∑ i : Fin n, a i * b i) ∧
      ((∑ i : Fin n, b i ^ 2) + m * M * (∑ i : Fin n, a i ^ 2) =
        (m + M) * (∑ i : Fin n, a i * b i) ↔
        ∀ i : Fin n, b i = m * a i ∨ b i = M * a i)) ∧
    (∀ {n : ℕ} (m₁ M₁ m₂ M₂ : ℝ) (a b : Fin n → ℝ),
      0 < m₁ → 0 < m₂ →
      (∀ i : Fin n, m₁ ≤ a i ∧ a i ≤ M₁) →
      (∀ i : Fin n, m₂ ≤ b i ∧ b i ≤ M₂) →
      (∑ i : Fin n, a i ^ 2) * (∑ i : Fin n, b i ^ 2) ≤
        (M₁ * M₂ + m₁ * m₂) ^ 2 / (4 * m₁ * m₂ * M₁ * M₂) *
          (∑ i : Fin n, a i * b i) ^ 2) ∧
    (∀ {n : ℕ} (m M : ℝ) (w x : Fin n → ℝ),
      0 < m → (∀ i : Fin n, 0 ≤ w i) → (∀ i : Fin n, m ≤ x i ∧ x i ≤ M) →
      (∑ i : Fin n, w i * x i) * (∑ i : Fin n, w i / x i) ≤
        (m + M) ^ 2 / (4 * m * M) * (∑ i : Fin n, w i) ^ 2) ∧
    (∀ {n : ℕ} (m M : ℝ) (x : Fin n → ℝ),
      0 < m → (∀ i : Fin n, m ≤ x i ∧ x i ≤ M) →
      (∑ i : Fin n, x i) * (∑ i : Fin n, (x i)⁻¹) ≤
        (m + M) ^ 2 / (4 * m * M) * (n : ℝ) ^ 2) ∧
    (∀ {n : ℕ} (m M : ℝ) (w a b : Fin n → ℝ),
      0 < m → (∀ i : Fin n, 0 ≤ w i) → (∀ i : Fin n, 0 < b i) →
      (∀ i : Fin n, m ≤ a i / b i ∧ a i / b i ≤ M) →
      (∑ i : Fin n, w i * a i ^ 2) * (∑ i : Fin n, w i * b i ^ 2) ≤
        (m + M) ^ 2 / (4 * m * M) * (∑ i : Fin n, w i * a i * b i) ^ 2) := by
  sorry
