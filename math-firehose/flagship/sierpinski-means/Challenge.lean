import Mathlib

/-- Prefix arithmetic mean of the first `k` entries of `x : ℕ → ℝ`. -/
noncomputable def spA (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.range k, x i) / (k : ℝ)

/-- Prefix geometric mean of the first `k` entries of `x : ℕ → ℝ`. -/
noncomputable def spG (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∏ i ∈ Finset.range k, x i) ^ ((k : ℝ)⁻¹)

/-- Prefix harmonic mean of the first `k` entries of `x : ℕ → ℝ`. -/
noncomputable def spH (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) / ∑ i ∈ Finset.range k, (x i)⁻¹

/-- **Sierpiński's inequalities (1909)** with exact equality characterizations and
    the monotone step refinement: for `n ≥ 1` and `xᵢ > 0`,
    `A(x) * H(x)^(n-1) ≤ G(x)^n ≤ A(x)^(n-1) * H(x)`,
    with equality on either side (for `n ≥ 3`) iff all `xᵢ` are equal. -/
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
  sorry
