import Mathlib

/-- **Popoviciu's inequality (1965)** for convex real functions:
    (1) General `n ≥ 2` form: `(n-1) ∑ f((S - xᵢ)/(n-1)) ≤ ∑ f(xᵢ) + n(n-2) f(S/n)`.
    (2) Classical 3-variable form: `2 (f((x+y)/2) + f((y+z)/2) + f((z+x)/2)) ≤ f(x)+f(y)+f(z)+3f((x+y+z)/3)`. -/
theorem popoviciu_inequality {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f) :
    (∀ {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ), (∀ i, x i ∈ s) →
      let S : ℝ := ∑ i : Fin n, x i
      ((n : ℝ) - 1) * ∑ i : Fin n, f ((S - x i) / ((n : ℝ) - 1)) ≤
        (∑ i : Fin n, f (x i)) + ((n : ℝ) * ((n : ℝ) - 2)) * f (S / (n : ℝ))) ∧
    (∀ x y z : ℝ, x ∈ s → y ∈ s → z ∈ s →
      2 * (f ((x + y) / 2) + f ((y + z) / 2) + f ((z + x) / 2)) ≤
        f x + f y + f z + 3 * f ((x + y + z) / 3)) := by
  sorry
