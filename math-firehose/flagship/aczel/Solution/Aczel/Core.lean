import Mathlib

open scoped BigOperators

namespace Aczel

private lemma eq_of_sq_eq_sq_of_nonneg_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (h : x ^ 2 = y ^ 2) : x = y := by
  have hmul : (y - x) * (y + x) = 0 := by
    have h' : (y - x) * (y + x) = y ^ 2 - x ^ 2 := by ring
    rw [h', h, sub_self]
  rcases mul_eq_zero.mp hmul with h1 | h2
  · linarith
  · linarith

lemma aczel_core {n : ℕ} (a₀ b₀ : ℝ) (a b : Fin n → ℝ)
    (ha0 : 0 ≤ a₀) (hb0 : 0 ≤ b₀)
    (ha : ∑ i : Fin n, a i ^ 2 ≤ a₀ ^ 2)
    (hb : ∑ i : Fin n, b i ^ 2 ≤ b₀ ^ 2) :
    (a₀ ^ 2 - ∑ i : Fin n, a i ^ 2) * (b₀ ^ 2 - ∑ i : Fin n, b i ^ 2) ≤
      (a₀ * b₀ - ∑ i : Fin n, a i * b i) ^ 2 ∧
    (∑ i : Fin n, a i ^ 2 < a₀ ^ 2 → ∑ i : Fin n, b i ^ 2 < b₀ ^ 2 →
      ((a₀ ^ 2 - ∑ i : Fin n, a i ^ 2) * (b₀ ^ 2 - ∑ i : Fin n, b i ^ 2) =
        (a₀ * b₀ - ∑ i : Fin n, a i * b i) ^ 2 ↔
        ∃ c : ℝ, a₀ = c * b₀ ∧ ∀ i, a i = c * b i)) := by
  classical
  let A : ℝ := ∑ i : Fin n, a i ^ 2
  let B : ℝ := ∑ i : Fin n, b i ^ 2
  let C : ℝ := ∑ i : Fin n, a i * b i
  have hA0 : 0 ≤ A := by
    dsimp [A]
    exact Finset.sum_nonneg fun i _ => sq_nonneg (a i)
  have hB0 : 0 ≤ B := by
    dsimp [B]
    exact Finset.sum_nonneg fun i _ => sq_nonneg (b i)
  have hAeq : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA0
  have hBeq : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB0
  have hCS : C ^ 2 ≤ A * B := by
    dsimp [C, A, B]
    simpa using (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b)
  have hCabs : |C| ≤ Real.sqrt A * Real.sqrt B := by
    have h := Real.sqrt_le_sqrt hCS
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hA0 B] at h
    exact h
  have hC_le : C ≤ Real.sqrt A * Real.sqrt B := le_trans (le_abs_self C) hCabs
  have hAroot : Real.sqrt A ≤ a₀ := (Real.sqrt_le_iff).2 ⟨ha0, ha⟩
  have hBroot : Real.sqrt B ≤ b₀ := (Real.sqrt_le_iff).2 ⟨hb0, hb⟩
  have hAB_le : Real.sqrt A * Real.sqrt B ≤ a₀ * b₀ :=
    mul_le_mul hAroot hBroot (Real.sqrt_nonneg B) ha0
  have hgapEq0 : (a₀ * b₀ - Real.sqrt A * Real.sqrt B) ^ 2 -
      (a₀ ^ 2 - Real.sqrt A ^ 2) * (b₀ ^ 2 - Real.sqrt B ^ 2) =
      (a₀ * Real.sqrt B - b₀ * Real.sqrt A) ^ 2 := by ring
  have hgapEq : (a₀ * b₀ - Real.sqrt A * Real.sqrt B) ^ 2 -
      (a₀ ^ 2 - A) * (b₀ ^ 2 - B) =
      (a₀ * Real.sqrt B - b₀ * Real.sqrt A) ^ 2 := by
    simpa only [hAeq, hBeq] using hgapEq0
  have hgap : 0 ≤ (a₀ * b₀ - Real.sqrt A * Real.sqrt B) ^ 2 -
      (a₀ ^ 2 - A) * (b₀ ^ 2 - B) := by
    rw [hgapEq]
    exact sq_nonneg _
  have hd1 : 0 ≤ a₀ * b₀ - Real.sqrt A * Real.sqrt B := sub_nonneg.mpr hAB_le
  have hd12 : a₀ * b₀ - Real.sqrt A * Real.sqrt B ≤ a₀ * b₀ - C := by linarith
  have hsq_le : (a₀ * b₀ - Real.sqrt A * Real.sqrt B) ^ 2 ≤ (a₀ * b₀ - C) ^ 2 := by
    have h := mul_le_mul hd12 hd12 hd1 (le_trans hd1 hd12)
    simpa [sq] using h
  have hineq : (a₀ ^ 2 - A) * (b₀ ^ 2 - B) ≤ (a₀ * b₀ - C) ^ 2 := by linarith
  refine ⟨?_, ?_⟩
  · simpa [A, B, C] using hineq
  · intro ha_lt hb_lt
    have hb0_sq_pos : 0 < b₀ ^ 2 := lt_of_le_of_lt hB0 hb_lt
    have hb0_ne : b₀ ≠ 0 := by
      intro h0
      rw [h0] at hb0_sq_pos
      norm_num at hb0_sq_pos
    constructor
    · intro hEq
      have hD : (a₀ * b₀ - Real.sqrt A * Real.sqrt B) ^ 2 -
          (a₀ * b₀ - C) ^ 2 = (a₀ * Real.sqrt B - b₀ * Real.sqrt A) ^ 2 := by
        rw [← hgapEq, hEq]
      have hsq0 : (a₀ * Real.sqrt B - b₀ * Real.sqrt A) ^ 2 = 0 := by
        linarith [hD, hsq_le, sq_nonneg (a₀ * Real.sqrt B - b₀ * Real.sqrt A)]
      have hd1eq : (a₀ * b₀ - Real.sqrt A * Real.sqrt B) ^ 2 = (a₀ * b₀ - C) ^ 2 := by
        linarith [hD, hsq0]
      have hCeq : C = Real.sqrt A * Real.sqrt B := by
        have hd_eq := eq_of_sq_eq_sq_of_nonneg_le hd1 hd12 hd1eq
        linarith
      have hcross0 : a₀ * Real.sqrt B - b₀ * Real.sqrt A = 0 :=
        (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hsq0
      have hcross : a₀ * Real.sqrt B = b₀ * Real.sqrt A := by linarith
      let c : ℝ := a₀ / b₀
      have hroot : Real.sqrt A = c * Real.sqrt B := by
        dsimp [c]
        field_simp [hb0_ne]
        linarith [hcross]
      refine ⟨c, ?_, ?_⟩
      · dsimp [c]
        exact (div_mul_cancel₀ a₀ hb0_ne).symm
      · intro i
        have hsum_sq : ∑ j : Fin n, (a j - c * b j) ^ 2 = 0 := by
          have hexp : ∑ j : Fin n, (a j - c * b j) ^ 2 = A - 2 * c * C + c ^ 2 * B := by
            calc ∑ j : Fin n, (a j - c * b j) ^ 2
                = ∑ j : Fin n, (a j ^ 2 - 2 * c * (a j * b j) + c ^ 2 * b j ^ 2) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  ring
              _ = A - 2 * c * C + c ^ 2 * B := by
                  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
                  rw [← Finset.mul_sum, ← Finset.mul_sum]
          have hA2 : A = c ^ 2 * B := by
            calc A = Real.sqrt A ^ 2 := hAeq.symm
              _ = (c * Real.sqrt B) ^ 2 := by rw [hroot]
              _ = c ^ 2 * Real.sqrt B ^ 2 := by ring
              _ = c ^ 2 * B := by rw [hBeq]
          have hC2 : C = c * B := by
            calc C = Real.sqrt A * Real.sqrt B := hCeq
              _ = c * Real.sqrt B * Real.sqrt B := by rw [hroot]
              _ = c * Real.sqrt B ^ 2 := by ring
              _ = c * B := by rw [hBeq]
          rw [hexp, hA2, hC2]
          ring
        have hzero := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j (_ : j ∈ Finset.univ) => sq_nonneg (a j - c * b j))).mp hsum_sq i
          (Finset.mem_univ i)
        have hsub : a i - c * b i = 0 :=
          (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hzero
        linarith
    · rintro ⟨c, hc0, hc⟩
      have hA' : A = c ^ 2 * B := by
        dsimp [A, B]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hc j]
        ring
      have hC' : C = c * B := by
        dsimp [C, B]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hc j]
        ring
      show (a₀ ^ 2 - A) * (b₀ ^ 2 - B) = (a₀ * b₀ - C) ^ 2
      rw [hc0, hA', hC']
      ring

end Aczel
