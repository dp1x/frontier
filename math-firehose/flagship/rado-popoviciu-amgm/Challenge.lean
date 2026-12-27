import Mathlib

/-- Prefix arithmetic mean of the first `k` entries of `x : ℕ → ℝ`. -/
noncomputable def amPrefix (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.range k, x i) / (k : ℝ)

/-- Prefix geometric mean of the first `k` entries of `x : ℕ → ℝ`. -/
noncomputable def gmPrefix (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∏ i ∈ Finset.range k, x i) ^ ((k : ℝ)⁻¹)

/-- **Rado's inequality (1935)** and **Popoviciu's multiplicative inequality (1935)**
    refining AM–GM, with exact equality characterizations and monotonicity corollaries. -/
theorem rado_and_popoviciu_amgm (x : ℕ → ℝ) (hx : ∀ i : ℕ, 0 < x i) :
    (∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * (amPrefix x n - gmPrefix x n) ≤
        ((n + 1 : ℕ) : ℝ) * (amPrefix x (n + 1) - gmPrefix x (n + 1)) ∧
      ((n : ℝ) * (amPrefix x n - gmPrefix x n) =
        ((n + 1 : ℕ) : ℝ) * (amPrefix x (n + 1) - gmPrefix x (n + 1)) ↔
          x n = gmPrefix x n)) ∧
    (∀ n : ℕ, 1 ≤ n →
      (amPrefix x n / gmPrefix x n) ^ n ≤
        (amPrefix x (n + 1) / gmPrefix x (n + 1)) ^ (n + 1) ∧
      ((amPrefix x n / gmPrefix x n) ^ n =
        (amPrefix x (n + 1) / gmPrefix x (n + 1)) ^ (n + 1) ↔
          x n = amPrefix x n)) ∧
    (∀ n : ℕ, 1 ≤ n → gmPrefix x n ≤ amPrefix x n) := by
  sorry
