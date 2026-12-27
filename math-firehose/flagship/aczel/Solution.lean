import Solution.Aczel.Main

/-- Root-namespace wrapper matching the locked `Challenge.lean` declaration. -/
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
  exact Aczel.aczel_full_aux a₀ b₀ a b ha hb
