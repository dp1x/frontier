import Mathlib

/-- **Petrović's inequality (1932)** for convex real functions on a set `s` containing `0`:
    (1) Standard `n ≥ 1` form: `∑ f(xᵢ) ≤ f(∑ xᵢ) + (n - 1) f(0)`.
    (2) Weighted form for `pᵢ ≥ 1`: `∑ pᵢ f(xᵢ) ≤ f(∑ pᵢ xᵢ) + (∑ pᵢ - 1) f(0)`.
    (3) Superadditivity corollary when `f 0 ≤ 0`: `∑ f(xᵢ) ≤ f(∑ xᵢ)`.
    (4) Exact equality characterization under `StrictConvexOn` when `0 < ∑ xᵢ`. -/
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
  sorry
