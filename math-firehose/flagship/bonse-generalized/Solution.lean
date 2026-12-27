import Solution.Bonse.Main

/-- Root-namespace wrapper matching the locked `Challenge.lean` declaration. -/
theorem bonse_generalized_and_primes :
    (∀ (μ lam : ℝ), 1 < μ → μ ≤ lam →
      ∀ (a : ℕ → ℝ), a 0 = μ → Monotone a → (∀ i : ℕ, a (i + 1) ≤ lam * a i) →
      ∀ n : ℕ,
        let K : ℝ := 2 + 3 * (Real.log lam / Real.log μ)
        (K ≤ (n : ℝ) → a n ^ 2 ≤ ∏ i ∈ Finset.range n, a i) ∧
        (K < (n : ℝ) → a n ^ 2 < ∏ i ∈ Finset.range n, a i)) ∧
    (∀ n : ℕ, 4 ≤ n →
      (Nat.nth Nat.Prime n) ^ 2 < ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) := by
  exact Bonse.bonse_generalized_and_primes_aux
