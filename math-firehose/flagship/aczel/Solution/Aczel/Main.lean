import Mathlib
import Solution.Aczel.Core

open scoped BigOperators

namespace Aczel

theorem aczel_full_aux {n : ℕ} (a₀ b₀ : ℝ) (a b : Fin n → ℝ)
    (ha : ∑ i : Fin n, a i ^ 2 ≤ a₀ ^ 2)
    (hb : ∑ i : Fin n, b i ^ 2 ≤ b₀ ^ 2) :
    (a₀ ^ 2 - ∑ i : Fin n, a i ^ 2) * (b₀ ^ 2 - ∑ i : Fin n, b i ^ 2) ≤
      (a₀ * b₀ - ∑ i : Fin n, a i * b i) ^ 2 ∧
    (∑ i : Fin n, a i ^ 2 < a₀ ^ 2 → ∑ i : Fin n, b i ^ 2 < b₀ ^ 2 →
      ((a₀ ^ 2 - ∑ i : Fin n, a i ^ 2) * (b₀ ^ 2 - ∑ i : Fin n, b i ^ 2) =
        (a₀ * b₀ - ∑ i : Fin n, a i * b i) ^ 2 ↔
        ∃ c : ℝ, (a₀ = c * b₀ ∧ ∀ i, a i = c * b i) ∨
                 (b₀ = c * a₀ ∧ ∀ i, b i = c * a i))) := by
  classical
  let a' : Fin n → ℝ := fun i => if 0 ≤ a₀ then a i else -a i
  let b' : Fin n → ℝ := fun i => if 0 ≤ b₀ then b i else -b i
  let sA : ℝ := if 0 ≤ a₀ then 1 else -1
  let sB : ℝ := if 0 ≤ b₀ then 1 else -1
  have ha'_sq : ∀ i, a' i ^ 2 = a i ^ 2 := by
    intro i
    by_cases h : 0 ≤ a₀ <;> simp [a', h]
  have hb'_sq : ∀ i, b' i ^ 2 = b i ^ 2 := by
    intro i
    by_cases h : 0 ≤ b₀ <;> simp [b', h]
  have hA'sq : ∑ i : Fin n, a' i ^ 2 = ∑ i : Fin n, a i ^ 2 :=
    Finset.sum_congr rfl fun i _ => ha'_sq i
  have hB'sq : ∑ i : Fin n, b' i ^ 2 = ∑ i : Fin n, b i ^ 2 :=
    Finset.sum_congr rfl fun i _ => hb'_sq i
  have ha' : ∑ i : Fin n, a' i ^ 2 ≤ |a₀| ^ 2 := by
    rw [hA'sq, sq_abs]
    exact ha
  have hb' : ∑ i : Fin n, b' i ^ 2 ≤ |b₀| ^ 2 := by
    rw [hB'sq, sq_abs]
    exact hb
  have hcore := aczel_core |a₀| |b₀| a' b' (abs_nonneg _) (abs_nonneg _) ha' hb'
  have hAabs : |a₀| = sA * a₀ := by
    by_cases h : 0 ≤ a₀
    · simp [sA, h, abs_of_nonneg h]
    · have hlt : a₀ < 0 := lt_of_not_ge h
      simp [sA, h, abs_of_neg hlt]
  have hBabs : |b₀| = sB * b₀ := by
    by_cases h : 0 ≤ b₀
    · simp [sB, h, abs_of_nonneg h]
    · have hlt : b₀ < 0 := lt_of_not_ge h
      simp [sB, h, abs_of_neg hlt]
  have hsAsq : sA * sA = 1 := by
    by_cases h : 0 ≤ a₀ <;> simp [sA, h]
  have hsBsq : sB * sB = 1 := by
    by_cases h : 0 ≤ b₀ <;> simp [sB, h]
  have ha'_apply : ∀ i, a' i = sA * a i := by
    intro i
    by_cases h : 0 ≤ a₀ <;> simp [a', sA, h]
  have hb'_apply : ∀ i, b' i = sB * b i := by
    intro i
    by_cases h : 0 ≤ b₀ <;> simp [b', sB, h]
  have hCsign : (∑ i : Fin n, a' i * b' i) =
      (sA * sB) * (∑ i : Fin n, a i * b i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ha'_apply i, hb'_apply i]
    ring
  have hprod : |a₀| * |b₀| = (sA * sB) * (a₀ * b₀) := by
    rw [hAabs, hBabs]
    ring
  have hsq1 : (sA * sB) ^ 2 = 1 := by
    calc (sA * sB) ^ 2 = (sA * sA) * (sB * sB) := by ring
      _ = 1 := by rw [hsAsq, hsBsq, mul_one]
  have hRHSsq : (|a₀| * |b₀| - ∑ i : Fin n, a' i * b' i) ^ 2 =
      (a₀ * b₀ - ∑ i : Fin n, a i * b i) ^ 2 := by
    rw [hprod, hCsign]
    calc ((sA * sB) * (a₀ * b₀) - (sA * sB) * (∑ i : Fin n, a i * b i)) ^ 2
        = (sA * sB) ^ 2 * (a₀ * b₀ - ∑ i : Fin n, a i * b i) ^ 2 := by ring
      _ = (a₀ * b₀ - ∑ i : Fin n, a i * b i) ^ 2 := by rw [hsq1, one_mul]
  constructor
  · have h := hcore.1
    rwa [sq_abs a₀, sq_abs b₀, hA'sq, hB'sq, hRHSsq] at h
  · intro ha_lt hb_lt
    have ha'_lt : ∑ i : Fin n, a' i ^ 2 < |a₀| ^ 2 := by
      rw [hA'sq, sq_abs]
      exact ha_lt
    have hb'_lt : ∑ i : Fin n, b' i ^ 2 < |b₀| ^ 2 := by
      rw [hB'sq, sq_abs]
      exact hb_lt
    have hcoreeq := hcore.2 ha'_lt hb'_lt
    have hLHS : (|a₀| ^ 2 - ∑ i : Fin n, a' i ^ 2) *
        (|b₀| ^ 2 - ∑ i : Fin n, b' i ^ 2) =
        (a₀ ^ 2 - ∑ i : Fin n, a i ^ 2) * (b₀ ^ 2 - ∑ i : Fin n, b i ^ 2) := by
      rw [sq_abs a₀, sq_abs b₀, hA'sq, hB'sq]
    rw [hLHS, hRHSsq] at hcoreeq
    have ha_split : ∀ i, a i = sA * a' i := by
      intro i
      calc a i = (sA * sA) * a i := by rw [hsAsq, one_mul]
        _ = sA * (sA * a i) := by ring
        _ = sA * a' i := by rw [← ha'_apply i]
    have hb_split : ∀ i, b i = sB * b' i := by
      intro i
      calc b i = (sB * sB) * b i := by rw [hsBsq, one_mul]
        _ = sB * (sB * b i) := by ring
        _ = sB * b' i := by rw [← hb'_apply i]
    have ha0_split : a₀ = sA * |a₀| := by
      calc a₀ = (sA * sA) * a₀ := by rw [hsAsq, one_mul]
        _ = sA * (sA * a₀) := by ring
        _ = sA * |a₀| := by rw [← hAabs]
    have hb0_split : b₀ = sB * |b₀| := by
      calc b₀ = (sB * sB) * b₀ := by rw [hsBsq, one_mul]
        _ = sB * (sB * b₀) := by ring
        _ = sB * |b₀| := by rw [← hBabs]
    have hex_iff : (∃ c : ℝ, |a₀| = c * |b₀| ∧ ∀ i, a' i = c * b' i) ↔
        (∃ c : ℝ, a₀ = c * b₀ ∧ ∀ i, a i = c * b i) := by
      constructor
      · rintro ⟨c, h1, h2⟩
        refine ⟨c * sA * sB, ?_, ?_⟩
        · calc a₀ = sA * |a₀| := ha0_split
            _ = sA * (c * |b₀|) := by rw [h1]
            _ = sA * (c * (sB * b₀)) := by rw [hBabs]
            _ = c * sA * sB * b₀ := by ring
        · intro i
          calc a i = sA * a' i := ha_split i
            _ = sA * (c * b' i) := by rw [h2 i]
            _ = sA * (c * (sB * b i)) := by rw [hb'_apply i]
            _ = c * sA * sB * b i := by ring
      · rintro ⟨c, h1, h2⟩
        refine ⟨sA * c * sB, ?_, ?_⟩
        · calc |a₀| = sA * a₀ := hAabs
            _ = sA * (c * b₀) := by rw [h1]
            _ = sA * (c * (sB * |b₀|)) :=
                congrArg (fun t => sA * (c * t)) hb0_split
            _ = sA * c * sB * |b₀| := by ring
        · intro i
          calc a' i = sA * a i := ha'_apply i
            _ = sA * (c * b i) := by rw [h2 i]
            _ = sA * (c * (sB * b' i)) := by rw [hb_split i]
            _ = sA * c * sB * b' i := by ring
    rw [hcoreeq, hex_iff]
    constructor
    · rintro ⟨c, h1, h2⟩
      exact ⟨c, Or.inl ⟨h1, h2⟩⟩
    · rintro ⟨c, h1 | h1⟩
      · exact ⟨c, h1.1, h1.2⟩
      · have hA0 : 0 ≤ ∑ i : Fin n, a i ^ 2 :=
          Finset.sum_nonneg fun i _ => sq_nonneg (a i)
        have hB0 : 0 ≤ ∑ i : Fin n, b i ^ 2 :=
          Finset.sum_nonneg fun i _ => sq_nonneg (b i)
        have ha0_sq_pos : 0 < a₀ ^ 2 := lt_of_le_of_lt hA0 ha_lt
        have hb0_sq_pos : 0 < b₀ ^ 2 := lt_of_le_of_lt hB0 hb_lt
        have ha0_ne : a₀ ≠ 0 := by
          intro h0
          rw [h0] at ha0_sq_pos
          norm_num at ha0_sq_pos
        have hb0_ne : b₀ ≠ 0 := by
          intro h0
          rw [h0] at hb0_sq_pos
          norm_num at hb0_sq_pos
        have hcne : c ≠ 0 := by
          intro hc
          have hb0z : b₀ = 0 := by
            have := h1.1
            rw [hc, zero_mul] at this
            exact this
          exact hb0_ne hb0z
        refine ⟨c⁻¹, ?_, ?_⟩
        · calc a₀ = (c⁻¹ * c) * a₀ := by rw [inv_mul_cancel₀ hcne, one_mul]
            _ = c⁻¹ * (c * a₀) := by ring
            _ = c⁻¹ * b₀ := by rw [← h1.1]
        · intro i
          calc a i = (c⁻¹ * c) * a i := by rw [inv_mul_cancel₀ hcne, one_mul]
            _ = c⁻¹ * (c * a i) := by ring
            _ = c⁻¹ * b i := by rw [← h1.2 i]

end Aczel
