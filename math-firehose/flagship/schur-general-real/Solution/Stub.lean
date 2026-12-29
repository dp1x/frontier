import Mathlib

/-- **Schur's inequality for all real exponents `r : ℝ`** with all three exact equality
    characterizations (`r = 0`, `r > 0`, and `r < 0` on positive triples). -/
theorem schur_general_real :
    (∀ (r : ℝ), 0 ≤ r → ∀ (x y z : ℝ), 0 ≤ x → 0 ≤ y → 0 ≤ z →
      0 ≤ x ^ r * (x - y) * (x - z) + y ^ r * (y - z) * (y - x) +
        z ^ r * (z - x) * (z - y)) ∧
    (∀ (x y z : ℝ), 0 ≤ x → 0 ≤ y → 0 ≤ z →
      (x ^ (0 : ℝ) * (x - y) * (x - z) + y ^ (0 : ℝ) * (y - z) * (y - x) +
        z ^ (0 : ℝ) * (z - x) * (z - y) = 0 ↔ x = y ∧ y = z)) ∧
    (∀ (r : ℝ), 0 < r → ∀ (x y z : ℝ), 0 ≤ x → 0 ≤ y → 0 ≤ z →
      (x ^ r * (x - y) * (x - z) + y ^ r * (y - z) * (y - x) +
        z ^ r * (z - x) * (z - y) = 0 ↔
        (x = y ∧ y = z) ∨ (x = y ∧ z = 0) ∨ (y = z ∧ x = 0) ∨ (z = x ∧ y = 0))) ∧
    (∀ (r : ℝ), r < 0 → ∀ (x y z : ℝ), 0 < x → 0 < y → 0 < z →
      0 ≤ x ^ r * (x - y) * (x - z) + y ^ r * (y - z) * (y - x) +
        z ^ r * (z - x) * (z - y) ∧
      (x ^ r * (x - y) * (x - z) + y ^ r * (y - z) * (y - x) +
        z ^ r * (z - x) * (z - y) = 0 ↔ x = y ∧ y = z)) := by
  sorry
