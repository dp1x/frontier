import Solution.Alzer.Helpers

open scoped BigOperators

namespace Alzer

lemma psi_le_iff {Gx Gy a b : ℝ} (hGy : 0 < Gy) (ha : 0 < a) (hab : a < b)
    (hb : b ≤ 1 / 2) :
    psi Gx Gy a ≤ psi Gx Gy b ↔
      Gx / Gy ≤ (a / (1 - a)) * (b / (1 - b)) := by
  have h1a : 0 < 1 - a := by linarith
  have h1b : 0 < 1 - b := by linarith
  have hbpos : 0 < b := lt_trans ha hab
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdiff : psi Gx Gy b - psi Gx Gy a =
      (b - a) * (Gy / ((1 - a) * (1 - b)) - Gx / (a * b)) := by
    unfold psi
    field_simp [ne_of_gt ha, ne_of_gt hbpos, ne_of_gt h1a, ne_of_gt h1b]
    ring
  have hiff : psi Gx Gy a ≤ psi Gx Gy b ↔
      0 ≤ Gy / ((1 - a) * (1 - b)) - Gx / (a * b) := by
    constructor
    · intro h
      have h0 : 0 ≤ psi Gx Gy b - psi Gx Gy a := by linarith
      rw [hdiff] at h0
      by_contra hneg
      have hlt : (b - a) * (Gy / ((1 - a) * (1 - b)) - Gx / (a * b)) < 0 :=
        mul_neg_of_pos_of_neg hba (lt_of_not_ge hneg)
      linarith
    · intro h0
      have hnn : 0 ≤ (b - a) * (Gy / ((1 - a) * (1 - b)) - Gx / (a * b)) :=
        mul_nonneg (le_of_lt hba) h0
      rw [← hdiff] at hnn
      linarith
  rw [hiff]
  have hden1 : 0 < (1 - a) * (1 - b) := mul_pos h1a h1b
  have hden2 : 0 < a * b := mul_pos ha hbpos
  have hsub_iff : 0 ≤ Gy / ((1 - a) * (1 - b)) - Gx / (a * b) ↔
      Gx / (a * b) ≤ Gy / ((1 - a) * (1 - b)) := by
    constructor <;> intro h <;> linarith
  rw [hsub_iff, div_le_div_iff_pos hden2 hden1]
  have hprod_eq : (a / (1 - a)) * (b / (1 - b)) =
      (a * b) / ((1 - a) * (1 - b)) := by
    field_simp [ne_of_gt h1a, ne_of_gt h1b]
  rw [hprod_eq, div_le_div_iff_pos hGy hden1]
  constructor <;> intro h <;> nlinarith [h]

lemma psi_eq_iff {Gx Gy a b : ℝ} (hGy : 0 < Gy) (ha : 0 < a) (hab : a < b)
    (hb : b ≤ 1 / 2) :
    psi Gx Gy a = psi Gx Gy b ↔
      Gx / Gy = (a / (1 - a)) * (b / (1 - b)) := by
  have h1a : 0 < 1 - a := by linarith
  have h1b : 0 < 1 - b := by linarith
  have hbpos : 0 < b := lt_trans ha hab
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdiff : psi Gx Gy b - psi Gx Gy a =
      (b - a) * (Gy / ((1 - a) * (1 - b)) - Gx / (a * b)) := by
    unfold psi
    field_simp [ne_of_gt ha, ne_of_gt hbpos, ne_of_gt h1a, ne_of_gt h1b]
    ring
  have hiff : psi Gx Gy a = psi Gx Gy b ↔
      Gy / ((1 - a) * (1 - b)) - Gx / (a * b) = 0 := by
    constructor
    · intro h
      have h0 : psi Gx Gy b - psi Gx Gy a = 0 := by linarith
      rw [hdiff] at h0
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact absurd h1 (ne_of_gt hba)
      · exact h1
    · intro hX
      have hprod0 : (b - a) * (Gy / ((1 - a) * (1 - b)) - Gx / (a * b)) = 0 := by
        rw [hX, mul_zero]
      have hX0 : Gy / ((1 - a) * (1 - b)) - Gx / (a * b) = 0 :=
        (mul_eq_zero.mp hprod0).resolve_left (ne_of_gt hba)
      have hd0 : psi Gx Gy b - psi Gx Gy a = 0 := by
        rw [hdiff, hX0, mul_zero]
      linarith
  rw [hiff]
  have hden1 : 0 < (1 - a) * (1 - b) := mul_pos h1a h1b
  have hden2 : 0 < a * b := mul_pos ha hbpos
  have hsub_eq : Gy / ((1 - a) * (1 - b)) - Gx / (a * b) = 0 ↔
      Gx / (a * b) = Gy / ((1 - a) * (1 - b)) := by
    constructor <;> intro h <;> linarith
  rw [hsub_eq, div_eq_div_iff_pos hden2 hden1]
  have hprod_eq : (a / (1 - a)) * (b / (1 - b)) =
      (a * b) / ((1 - a) * (1 - b)) := by
    field_simp [ne_of_gt h1a, ne_of_gt h1b]
  rw [hprod_eq, div_eq_div_iff_pos hGy hden1]
  constructor <;> intro h <;> nlinarith [h]

end Alzer
