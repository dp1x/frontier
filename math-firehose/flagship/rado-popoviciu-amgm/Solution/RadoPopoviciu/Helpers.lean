import Mathlib

open scoped BigOperators

/-- Prefix arithmetic mean of the first `k` entries of `x : ℕ → ℝ`. -/
noncomputable def amPrefix (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.range k, x i) / (k : ℝ)

/-- Prefix geometric mean of the first `k` entries of `x : ℕ → ℝ`. -/
noncomputable def gmPrefix (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∏ i ∈ Finset.range k, x i) ^ ((k : ℝ)⁻¹)

namespace RadoPopoviciu

lemma log_pair_ineq {n : ℕ} (hn : 0 < n) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huv : u ^ n * v = 1) :
    (n : ℝ) + 1 ≤ (n : ℝ) * u + v ∧
      ((n : ℝ) + 1 = (n : ℝ) * u + v ↔ u = 1 ∧ v = 1) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hloguv : (n : ℝ) * Real.log u + Real.log v = 0 := by
    have h := congrArg Real.log huv
    rw [Real.log_mul (pow_ne_zero n (ne_of_gt hu)) (ne_of_gt hv), Real.log_pow,
      Real.log_one] at h
    exact h
  have hle : (n : ℝ) * Real.log u + Real.log v
      ≤ (n : ℝ) * (u - 1) + (v - 1) := by
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu) hnR.le
    have h2 := Real.log_le_sub_one_of_pos hv
    linarith
  have hbound : (n : ℝ) + 1 ≤ (n : ℝ) * u + v := by
    have h0 : (0 : ℝ) ≤ (n : ℝ) * (u - 1) + (v - 1) := by linarith
    nlinarith [h0]
  refine ⟨hbound, ?_⟩
  constructor
  · intro heq
    have hzero : (n : ℝ) * (u - 1) + (v - 1) = 0 := by nlinarith [heq]
    have hu1 : u = 1 := by
      by_contra hne
      have hlt := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hu hne) hnR
      have h2 := Real.log_le_sub_one_of_pos hv
      linarith
    have hv1 : v = 1 := by
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos hv hne
      have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu) hnR.le
      linarith
    exact ⟨hu1, hv1⟩
  · rintro ⟨rfl, rfl⟩
    ring

lemma pow_mul_le_one_of_linear {n : ℕ} (hn : 0 < n) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hlin : (n : ℝ) * a + b = (n : ℝ) + 1) :
    a ^ n * b ≤ 1 ∧ (a ^ n * b = 1 ↔ a = 1 ∧ b = 1) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog_prod : Real.log (a ^ n * b) = (n : ℝ) * Real.log a + Real.log b := by
    rw [Real.log_mul (pow_ne_zero n (ne_of_gt ha)) (ne_of_gt hb), Real.log_pow]
  have hle : (n : ℝ) * Real.log a + Real.log b ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ha) hnR.le
    have h2 := Real.log_le_sub_one_of_pos hb
    have h0 : (n : ℝ) * (a - 1) + (b - 1) = 0 := by nlinarith [hlin]
    linarith
  have hprod_le : a ^ n * b ≤ 1 := by
    have hlog_le := hle
    rw [← hlog_prod, ← Real.log_one] at hlog_le
    exact (Real.log_le_log_iff (mul_pos (pow_pos ha n) hb) zero_lt_one).mp hlog_le
  refine ⟨hprod_le, ?_⟩
  constructor
  · intro heq
    have hlog0 : (n : ℝ) * Real.log a + Real.log b = 0 := by
      rw [← hlog_prod, heq, Real.log_one]
    have hzero : (n : ℝ) * (a - 1) + (b - 1) = 0 := by nlinarith [hlin]
    have ha1 : a = 1 := by
      by_contra hne
      have hlt := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos ha hne) hnR
      have h2 := Real.log_le_sub_one_of_pos hb
      linarith
    have hb1 : b = 1 := by
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos hb hne
      have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ha) hnR.le
      linarith
    exact ⟨ha1, hb1⟩
  · rintro ⟨rfl, rfl⟩
    simp

lemma amPrefix_pos (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) {k : ℕ} (hk : 0 < k) :
    0 < amPrefix x k := by
  unfold amPrefix
  apply div_pos
  · exact Finset.sum_pos (fun i _ => hx i) ⟨0, Finset.mem_range.mpr hk⟩
  · exact_mod_cast hk

lemma gmPrefix_pos (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) (k : ℕ) : 0 < gmPrefix x k := by
  unfold gmPrefix
  exact Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => hx i) _

lemma gmPrefix_pow (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) {k : ℕ} (hk : 0 < k) :
    (gmPrefix x k) ^ k = ∏ i ∈ Finset.range k, x i := by
  unfold gmPrefix
  simpa using (Real.rpow_inv_natCast_pow
    (x := ∏ i ∈ Finset.range k, x i)
    (le_of_lt (Finset.prod_pos fun i _ => hx i)) (Nat.ne_of_gt hk))

lemma amPrefix_step (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    ((n + 1 : ℕ) : ℝ) * amPrefix x (n + 1) = (n : ℝ) * amPrefix x n + x n := by
  unfold amPrefix
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  rw [mul_div_cancel₀ _ hn1, mul_div_cancel₀ _ hnR, Finset.sum_range_succ]

end RadoPopoviciu
