import Mathlib

/-- **Farhadian–Ponomarenko generalization of Bonse's inequality (2025)**,
    *American Mathematical Monthly* 132(1):14, plus **Bonse's inequality (1907)** for primes.
    (0-indexed: `a 0 = μ` plays the role of `a₁ = μ`, so `∏_{i < n} a i` is `a₁ ⋯ aₙ`
    and `a n` is `a_{n+1}`.) -/
theorem bonse_generalized_and_primes :
    (∀ (μ lam : ℝ), 1 < μ → μ ≤ lam →
      ∀ (a : ℕ → ℝ), a 0 = μ → Monotone a → (∀ i : ℕ, a (i + 1) ≤ lam * a i) →
      ∀ n : ℕ,
        let K : ℝ := 2 + 3 * (Real.log lam / Real.log μ)
        (K ≤ (n : ℝ) → a n ^ 2 ≤ ∏ i ∈ Finset.range n, a i) ∧
        (K < (n : ℝ) → a n ^ 2 < ∏ i ∈ Finset.range n, a i)) ∧
    (∀ n : ℕ, 4 ≤ n →
      (Nat.nth Nat.Prime n) ^ 2 < ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) := by
  sorry
