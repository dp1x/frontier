import Solution.RadoPopoviciu.Main

/-- Root-namespace wrapper matching the locked `Challenge.lean` declaration. -/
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
  exact RadoPopoviciu.rado_and_popoviciu_amgm_aux x hx
