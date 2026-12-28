import Solution.Sierpinski.Main

/-- Root-namespace wrapper matching the locked `Challenge.lean` declaration. -/
theorem sierpinski_means :
    (∀ (x : ℕ → ℝ), (∀ i, 0 < x i) → ∀ n : ℕ, 1 ≤ n →
      let R : ℕ → ℝ := fun k => spA x k ^ (k - 1) * spH x k / spG x k ^ k
      (R n ≤ R (n + 1)) ∧
      (2 ≤ n → (R n = R (n + 1) ↔ (∀ i < n, x i = x 0) ∧ x n = spA x n))) ∧
    (∀ {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i),
      let A := (∑ i : Fin n, x i) / (n : ℝ)
      let G := (∏ i : Fin n, x i) ^ ((n : ℝ)⁻¹)
      let H := (n : ℝ) / ∑ i : Fin n, (x i)⁻¹
      G ^ n ≤ A ^ (n - 1) * H ∧
      A * H ^ (n - 1) ≤ G ^ n ∧
      (3 ≤ n → (G ^ n = A ^ (n - 1) * H ↔ ∀ i j : Fin n, x i = x j)) ∧
      (3 ≤ n → (A * H ^ (n - 1) = G ^ n ↔ ∀ i j : Fin n, x i = x j))) := by
  exact Sierpinski.sierpinski_aux
