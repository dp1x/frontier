import Solution.Sierpinski.Helpers

open scoped BigOperators

namespace Sierpinski

lemma spA_succ (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    spA x (n + 1) = ((n : ℝ) * spA x n + x n) / ((n : ℝ) + 1) := by
  have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  unfold spA
  rw [Finset.sum_range_succ, hcast, mul_div_cancel₀ _ hnne]

lemma spH_succ (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) {n : ℕ} (hn : 0 < n) :
    spH x (n + 1) = ((n : ℝ) + 1) /
      ((n : ℝ) / spH x n + 1 / (x n)) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hIpos : 0 < ∑ i ∈ Finset.range n, (x i)⁻¹ :=
    Finset.sum_pos (fun i _ => inv_pos.mpr (hx i)) ⟨0, Finset.mem_range.mpr hn⟩
  have hIne : (∑ i ∈ Finset.range n, (x i)⁻¹) ≠ 0 := ne_of_gt hIpos
  have hratio : (n : ℝ) / ((n : ℝ) / (∑ i ∈ Finset.range n, (x i)⁻¹)) =
      ∑ i ∈ Finset.range n, (x i)⁻¹ := by
    field_simp [hnR, hIne]
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  unfold spH
  rw [Finset.sum_range_succ, hcast, hratio]
  simp [one_div]

lemma spG_succ_pow (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) {n : ℕ} (hn : 1 ≤ n) :
    spG x (n + 1) ^ (n + 1) = spG x n ^ n * x n := by
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  rw [spG_pow x hx (Nat.succ_pos n), spG_pow x hx hn0, Finset.prod_range_succ]

lemma key_ineq {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a * b ≤ 1) :
    a * ((n : ℝ) + b) / ((n : ℝ) + 1) ≤
      (((n : ℝ) + a) / ((n : ℝ) + 1)) ^ n := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hn
  have hn1pos : 0 < (n : ℝ) + 1 := by positivity
  let t : ℝ := (a - 1) / ((n : ℝ) + 1)
  have hlin : ((n : ℝ) + a) / ((n : ℝ) + 1) = 1 + t := by
    dsimp [t]
    field_simp [ne_of_gt hn1pos]
    ring
  have hlin2 : ((n : ℝ) * a + 1) / ((n : ℝ) + 1) = 1 + (n : ℝ) * t := by
    dsimp [t]
    field_simp [ne_of_gt hn1pos]
    ring
  have ht_gt : -1 < t := by
    dsimp [t]
    rw [lt_div_iff₀ hn1pos]
    nlinarith [ha, hnR]
  have hnum : a * ((n : ℝ) + b) ≤ (n : ℝ) * a + 1 := by nlinarith
  have hU : a * ((n : ℝ) + b) / ((n : ℝ) + 1) ≤ 1 + (n : ℝ) * t := by
    rw [← hlin2]
    exact div_le_div_of_nonneg_right hnum (le_of_lt hn1pos)
  have hbern : 1 + (n : ℝ) * t ≤ (1 + t) ^ n :=
    one_add_mul_le_pow (a := t) (by linarith) n
  rw [hlin]
  exact le_trans hU hbern

lemma key_ineq_eq_iff {n : ℕ} (hn : 2 ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a * b ≤ 1) :
    (a * ((n : ℝ) + b) / ((n : ℝ) + 1) =
        (((n : ℝ) + a) / ((n : ℝ) + 1)) ^ n) ↔ a * b = 1 ∧ a = 1 := by
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hn1pos : 0 < (n : ℝ) + 1 := by positivity
  let t : ℝ := (a - 1) / ((n : ℝ) + 1)
  have hlin : ((n : ℝ) + a) / ((n : ℝ) + 1) = 1 + t := by
    dsimp [t]
    field_simp [ne_of_gt hn1pos]
    ring
  have hlin2 : ((n : ℝ) * a + 1) / ((n : ℝ) + 1) = 1 + (n : ℝ) * t := by
    dsimp [t]
    field_simp [ne_of_gt hn1pos]
    ring
  have ht_gt : -1 < t := by
    dsimp [t]
    rw [lt_div_iff₀ hn1pos]
    nlinarith [ha, show (0 : ℝ) < (n : ℝ) by exact_mod_cast lt_of_lt_of_le zero_lt_one hn1]
  have hnum : a * ((n : ℝ) + b) ≤ (n : ℝ) * a + 1 := by nlinarith
  have hU : a * ((n : ℝ) + b) / ((n : ℝ) + 1) ≤ 1 + (n : ℝ) * t := by
    rw [← hlin2]
    exact div_le_div_of_nonneg_right hnum (le_of_lt hn1pos)
  have hbern : 1 + (n : ℝ) * t ≤ (1 + t) ^ n :=
    one_add_mul_le_pow (a := t) (by linarith) n
  constructor
  · intro heq
    rw [hlin] at heq
    have hVeq : (1 + t) ^ n = 1 + (n : ℝ) * t := le_antisymm (by linarith) hbern
    have hUeq : a * ((n : ℝ) + b) / ((n : ℝ) + 1) = 1 + (n : ℝ) * t := by linarith
    have hUeq2 : a * ((n : ℝ) + b) / ((n : ℝ) + 1) =
        ((n : ℝ) * a + 1) / ((n : ℝ) + 1) := by
      rw [hUeq, hlin2]
    have hmul := congrArg (fun z => z * ((n : ℝ) + 1)) hUeq2
    have hl : (a * ((n : ℝ) + b) / ((n : ℝ) + 1)) * ((n : ℝ) + 1) =
        a * ((n : ℝ) + b) := div_mul_cancel₀ _ (ne_of_gt hn1pos)
    have hr : (((n : ℝ) * a + 1) / ((n : ℝ) + 1)) * ((n : ℝ) + 1) =
        (n : ℝ) * a + 1 := div_mul_cancel₀ _ (ne_of_gt hn1pos)
    rw [hl, hr] at hmul
    have hab1 : a * b = 1 := by nlinarith
    have ht0 : t = 0 := bernoulli_eq_imp hn ht_gt hVeq.symm
    have ha1 : a = 1 := by
      have hm := congrArg (fun z => z * ((n : ℝ) + 1)) ht0
      have hl2 : t * ((n : ℝ) + 1) = a - 1 := by
        dsimp [t]
        exact div_mul_cancel₀ _ (ne_of_gt hn1pos)
      rw [hl2, zero_mul] at hm
      linarith
    exact ⟨hab1, ha1⟩
  · rintro ⟨hab1, ha1⟩
    have hb1 : b = 1 := by nlinarith
    subst ha1
    subst hb1
    rw [one_mul, div_self (ne_of_gt hn1pos), div_self (ne_of_gt hn1pos), one_pow]

end Sierpinski
