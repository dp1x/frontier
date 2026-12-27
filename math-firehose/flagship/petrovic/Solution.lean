import Solution.Petrovic.Main

/-- Root-namespace wrapper matching the locked `Challenge.lean` declaration. -/
theorem petrovic_full {s : Set ℝ} {f : ℝ → ℝ} :
    (ConvexOn ℝ s f → (0 : ℝ) ∈ s →
      (∀ {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ),
        (∀ i, 0 ≤ x i) → (∑ i : Fin n, x i) ∈ s →
        ∑ i : Fin n, f (x i) ≤ f (∑ i : Fin n, x i) + ((n : ℝ) - 1) * f 0) ∧
      (∀ {n : ℕ} (hn : 1 ≤ n) (p x : Fin n → ℝ),
        (∀ i, 1 ≤ p i) → (∀ i, 0 ≤ x i) → (∑ i : Fin n, p i * x i) ∈ s →
        ∑ i : Fin n, p i * f (x i) ≤
          f (∑ i : Fin n, p i * x i) + ((∑ i : Fin n, p i) - 1) * f 0) ∧
      (f 0 ≤ 0 → ∀ {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ),
        (∀ i, 0 ≤ x i) → (∑ i : Fin n, x i) ∈ s →
        ∑ i : Fin n, f (x i) ≤ f (∑ i : Fin n, x i))) ∧
    (StrictConvexOn ℝ s f → (0 : ℝ) ∈ s →
      ∀ {n : ℕ} (x : Fin n → ℝ),
        (∀ i, 0 ≤ x i) → (∑ i : Fin n, x i) ∈ s → 0 < ∑ i : Fin n, x i →
        (∑ i : Fin n, f (x i) = f (∑ i : Fin n, x i) + ((n : ℝ) - 1) * f 0 ↔
          ∀ i j : Fin n, x i ≠ 0 → x j ≠ 0 → i = j)) := by
  exact Petrovic.petrovic_full_aux
