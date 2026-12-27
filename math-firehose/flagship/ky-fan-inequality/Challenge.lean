import Mathlib

/-- Arithmetic mean on `Fin n`. -/
noncomputable def kfA {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, x i) / (n : ℝ)

/-- Geometric mean on `Fin n`. -/
noncomputable def kfG {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∏ i : Fin n, x i) ^ ((n : ℝ)⁻¹)

/-- Harmonic mean on `Fin n`. -/
noncomputable def kfH {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (n : ℝ) / ∑ i : Fin n, (x i)⁻¹

/-- **Ky Fan's inequality (1950) and Wang–Wang's lower bound (1984)** with exact equality
    characterizations: for `n ≥ 1` and `xᵢ ∈ (0, 1/2]`,
    `H(x)/H(1-x) ≤ G(x)/G(1-x) ≤ A(x)/A(1-x)`,
    with equality on either side iff all `xᵢ` are equal. -/
theorem ky_fan_wang_wang {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i : Fin n, 0 < x i ∧ x i ≤ 1 / 2) :
    let y : Fin n → ℝ := fun i => 1 - x i
    (kfG x / kfG y ≤ kfA x / kfA y) ∧
    (kfG x / kfG y = kfA x / kfA y ↔ ∀ i j : Fin n, x i = x j) ∧
    (kfH x / kfH y ≤ kfG x / kfG y) ∧
    (kfH x / kfH y = kfG x / kfG y ↔ ∀ i j : Fin n, x i = x j) := by
  sorry
