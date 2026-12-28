import Mathlib

/-- Arithmetic mean on `Fin n`. -/
noncomputable def akA {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, x i) / (n : ℝ)

/-- Geometric mean on `Fin n`. -/
noncomputable def akG {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∏ i : Fin n, x i) ^ ((n : ℝ)⁻¹)

/-- **Alzer's additive Ky Fan inequality (1988)** with exact equality characterization:
    for `n ≥ 1` and `xᵢ ∈ (0, 1/2]`, `A(1 - x) - G(1 - x) ≤ A(x) - G(x)`,
    with equality iff all `xᵢ` are equal. -/
theorem alzer_ky_fan {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i : Fin n, 0 < x i ∧ x i ≤ 1 / 2) :
    let y : Fin n → ℝ := fun i => 1 - x i
    akA y - akG y ≤ akA x - akG x ∧
    (akA y - akG y = akA x - akG x ↔ ∀ i j : Fin n, x i = x j) := by
  sorry
