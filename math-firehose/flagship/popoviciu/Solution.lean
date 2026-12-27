import Solution.Popoviciu.Main

/-- Root-namespace wrapper matching the locked `Challenge.lean` declaration. -/
theorem popoviciu_inequality {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f) :
    (∀ {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ), (∀ i, x i ∈ s) →
      let S : ℝ := ∑ i : Fin n, x i
      ((n : ℝ) - 1) * ∑ i : Fin n, f ((S - x i) / ((n : ℝ) - 1)) ≤
        (∑ i : Fin n, f (x i)) + ((n : ℝ) * ((n : ℝ) - 2)) * f (S / (n : ℝ))) ∧
    (∀ x y z : ℝ, x ∈ s → y ∈ s → z ∈ s →
      2 * (f ((x + y) / 2) + f ((y + z) / 2) + f ((z + x) / 2)) ≤
        f x + f y + f z + 3 * f ((x + y + z) / 3)) := by
  exact popoviciu_inequality_aux hf
