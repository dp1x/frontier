import Mathlib

open scoped BigOperators

namespace Bonse

lemma bonse_prefix_bound {μ : ℝ} (hμ1 : 1 < μ) (a : ℕ → ℝ) (ha0 : a 0 = μ)
    (hmono : Monotone a) (m : ℕ) :
    μ ^ m ≤ ∏ i ∈ Finset.range m, a i := by
  have hμpos : 0 < μ := by linarith
  have hge : ∀ i : ℕ, μ ≤ a i := by
    intro i
    have h := hmono (Nat.zero_le i)
    simpa [ha0] using h
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.prod_range_succ, pow_succ]
      have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.range m, a i := by
        refine Finset.prod_nonneg fun i _ => ?_
        exact le_trans hμpos.le (hge i)
      exact mul_le_mul ih (hge m) hμpos.le hprod_nonneg

lemma bonse_product_split {a : ℕ → ℝ} {n : ℕ} (hn2 : 2 ≤ n) :
    (∏ i ∈ Finset.range n, a i) =
      (∏ i ∈ Finset.range (n - 2), a i) * a (n - 2) * a (n - 1) := by
  rw [show n - 1 = (n - 2) + 1 by omega]
  rw [← Finset.prod_range_succ (fun i => a i) (n - 2)]
  rw [← Finset.prod_range_succ (fun i => a i) ((n - 2) + 1)]
  have hidx : ((n - 2) + 1) + 1 = n := by omega
  rw [hidx]

lemma bonse_step_le {μ lam : ℝ} (hμ1 : 1 < μ) (hμle : μ ≤ lam)
    (a : ℕ → ℝ) (ha0 : a 0 = μ) (hmono : Monotone a)
    (hstep : ∀ i : ℕ, a (i + 1) ≤ lam * a i) {n : ℕ} (hn2 : 2 ≤ n)
    (hpow : lam ^ 3 ≤ μ ^ (n - 2)) :
    a n ^ 2 ≤ ∏ i ∈ Finset.range n, a i := by
  have hμpos : 0 < μ := by linarith
  have hlampos : 0 < lam := by linarith
  have hge : ∀ i : ℕ, μ ≤ a i := by
    intro i
    have h := hmono (Nat.zero_le i)
    simpa [ha0] using h
  have hpos : ∀ i : ℕ, 0 < a i := fun i => lt_of_lt_of_le hμpos (hge i)
  have hstep1 : a n ≤ lam * a (n - 1) := by
    have h := hstep (n - 1)
    rwa [show n - 1 + 1 = n by omega] at h
  have hstep2 : a (n - 1) ≤ lam * a (n - 2) := by
    have h := hstep (n - 2)
    rwa [show n - 2 + 1 = n - 1 by omega] at h
  have han : a n ≤ lam ^ 2 * a (n - 2) := by
    calc a n ≤ lam * a (n - 1) := hstep1
      _ ≤ lam * (lam * a (n - 2)) := mul_le_mul_of_nonneg_left hstep2 hlampos.le
      _ = lam ^ 2 * a (n - 2) := by ring
  have hsq : a n ^ 2 ≤ lam ^ 3 * a (n - 2) * a (n - 1) := by
    have h := mul_le_mul han hstep1 (le_of_lt (hpos n))
      (mul_nonneg (sq_nonneg lam) (le_of_lt (hpos (n - 2))))
    calc a n ^ 2 = a n * a n := by ring
      _ ≤ (lam ^ 2 * a (n - 2)) * (lam * a (n - 1)) := h
      _ = lam ^ 3 * a (n - 2) * a (n - 1) := by ring
  have hpow_mul : lam ^ 3 * a (n - 2) * a (n - 1) ≤
      μ ^ (n - 2) * a (n - 2) * a (n - 1) := by
    apply mul_le_mul_of_nonneg_right
    · exact mul_le_mul_of_nonneg_right hpow (le_of_lt (hpos (n - 2)))
    · exact le_of_lt (hpos (n - 1))
  have hprefix := bonse_prefix_bound hμ1 a ha0 hmono (n - 2)
  have hprod_ge : μ ^ (n - 2) * a (n - 2) * a (n - 1) ≤
      (∏ i ∈ Finset.range (n - 2), a i) * a (n - 2) * a (n - 1) := by
    apply mul_le_mul_of_nonneg_right
    · exact mul_le_mul_of_nonneg_right hprefix (le_of_lt (hpos (n - 2)))
    · exact le_of_lt (hpos (n - 1))
  rw [bonse_product_split (a := a) hn2]
  exact le_trans hsq (le_trans hpow_mul hprod_ge)

lemma bonse_step_lt {μ lam : ℝ} (hμ1 : 1 < μ) (hμle : μ ≤ lam)
    (a : ℕ → ℝ) (ha0 : a 0 = μ) (hmono : Monotone a)
    (hstep : ∀ i : ℕ, a (i + 1) ≤ lam * a i) {n : ℕ} (hn2 : 2 ≤ n)
    (hpow : lam ^ 3 < μ ^ (n - 2)) :
    a n ^ 2 < ∏ i ∈ Finset.range n, a i := by
  have hμpos : 0 < μ := by linarith
  have hlampos : 0 < lam := by linarith
  have hge : ∀ i : ℕ, μ ≤ a i := by
    intro i
    have h := hmono (Nat.zero_le i)
    simpa [ha0] using h
  have hpos : ∀ i : ℕ, 0 < a i := fun i => lt_of_lt_of_le hμpos (hge i)
  have hstep1 : a n ≤ lam * a (n - 1) := by
    have h := hstep (n - 1)
    rwa [show n - 1 + 1 = n by omega] at h
  have hstep2 : a (n - 1) ≤ lam * a (n - 2) := by
    have h := hstep (n - 2)
    rwa [show n - 2 + 1 = n - 1 by omega] at h
  have han : a n ≤ lam ^ 2 * a (n - 2) := by
    calc a n ≤ lam * a (n - 1) := hstep1
      _ ≤ lam * (lam * a (n - 2)) := mul_le_mul_of_nonneg_left hstep2 hlampos.le
      _ = lam ^ 2 * a (n - 2) := by ring
  have hsq : a n ^ 2 ≤ lam ^ 3 * a (n - 2) * a (n - 1) := by
    have h := mul_le_mul han hstep1 (le_of_lt (hpos n))
      (mul_nonneg (sq_nonneg lam) (le_of_lt (hpos (n - 2))))
    calc a n ^ 2 = a n * a n := by ring
      _ ≤ (lam ^ 2 * a (n - 2)) * (lam * a (n - 1)) := h
      _ = lam ^ 3 * a (n - 2) * a (n - 1) := by ring
  have hpow_lt : lam ^ 3 * a (n - 2) < μ ^ (n - 2) * a (n - 2) :=
    mul_lt_mul_of_pos_right hpow (hpos (n - 2))
  have hpow_lt2 : lam ^ 3 * a (n - 2) * a (n - 1) <
      μ ^ (n - 2) * a (n - 2) * a (n - 1) :=
    mul_lt_mul_of_pos_right hpow_lt (hpos (n - 1))
  have hprefix := bonse_prefix_bound hμ1 a ha0 hmono (n - 2)
  have hprod_ge : μ ^ (n - 2) * a (n - 2) * a (n - 1) ≤
      (∏ i ∈ Finset.range (n - 2), a i) * a (n - 2) * a (n - 1) := by
    apply mul_le_mul_of_nonneg_right
    · exact mul_le_mul_of_nonneg_right hprefix (le_of_lt (hpos (n - 2)))
    · exact le_of_lt (hpos (n - 1))
  rw [bonse_product_split (a := a) hn2]
  exact lt_of_le_of_lt hsq (lt_of_lt_of_le hpow_lt2 hprod_ge)

lemma bonse_general_part :
    ∀ (μ lam : ℝ), 1 < μ → μ ≤ lam →
      ∀ (a : ℕ → ℝ), a 0 = μ → Monotone a → (∀ i : ℕ, a (i + 1) ≤ lam * a i) →
      ∀ n : ℕ,
        let K : ℝ := 2 + 3 * (Real.log lam / Real.log μ)
        (K ≤ (n : ℝ) → a n ^ 2 ≤ ∏ i ∈ Finset.range n, a i) ∧
        (K < (n : ℝ) → a n ^ 2 < ∏ i ∈ Finset.range n, a i) := by
  intro μ lam hμ1 hμle a ha0 hmono hstep n
  dsimp only
  have hμpos : 0 < μ := by linarith
  have hlogμ : 0 < Real.log μ := Real.log_pos hμ1
  have hloglam : Real.log μ ≤ Real.log lam := Real.log_le_log hμpos hμle
  have hratio : 1 ≤ Real.log lam / Real.log μ := by
    rw [le_div_iff₀ hlogμ]
    simpa using hloglam
  have hK5 : (5 : ℝ) ≤ 2 + 3 * (Real.log lam / Real.log μ) := by linarith
  constructor
  · intro hKn
    have h5n : (5 : ℝ) ≤ (n : ℝ) := le_trans hK5 hKn
    have hn2 : 2 ≤ n := by
      have h5 : 5 ≤ n := by exact_mod_cast h5n
      omega
    have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub hn2]
      norm_num
    have hlogpow : 3 * Real.log lam ≤ ((n - 2 : ℕ) : ℝ) * Real.log μ := by
      have h1 : 3 * (Real.log lam / Real.log μ) ≤ (n : ℝ) - 2 := by linarith
      have hmul := mul_le_mul_of_nonneg_right h1 hlogμ.le
      rw [mul_assoc, div_mul_cancel₀ _ hlogμ.ne'] at hmul
      rwa [hcast]
    have hpow : lam ^ 3 ≤ μ ^ (n - 2) := by
      have hposlam : 0 < lam := by linarith
      have hlogineq : Real.log (lam ^ 3) ≤ Real.log (μ ^ (n - 2)) := by
        rw [Real.log_pow, Real.log_pow]
        exact hlogpow
      exact (Real.log_le_log_iff (pow_pos hposlam 3) (pow_pos hμpos (n - 2))).mp hlogineq
    exact bonse_step_le hμ1 hμle a ha0 hmono hstep hn2 hpow
  · intro hKn
    have h5n : (5 : ℝ) < (n : ℝ) := lt_of_le_of_lt hK5 hKn
    have hn2 : 2 ≤ n := by
      have h5 : 5 < n := by exact_mod_cast h5n
      omega
    have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub hn2]
      norm_num
    have hlogpow : 3 * Real.log lam < ((n - 2 : ℕ) : ℝ) * Real.log μ := by
      have h1 : 3 * (Real.log lam / Real.log μ) < (n : ℝ) - 2 := by linarith
      have hmul := mul_lt_mul_of_pos_right h1 hlogμ
      rw [mul_assoc, div_mul_cancel₀ _ hlogμ.ne'] at hmul
      rwa [hcast]
    have hpow : lam ^ 3 < μ ^ (n - 2) := by
      have hposlam : 0 < lam := by linarith
      have hlogineq : Real.log (lam ^ 3) < Real.log (μ ^ (n - 2)) := by
        rw [Real.log_pow, Real.log_pow]
        exact hlogpow
      exact (Real.log_lt_log_iff (pow_pos hposlam 3) (pow_pos hμpos (n - 2))).mp hlogineq
    exact bonse_step_lt hμ1 hμle a ha0 hmono hstep hn2 hpow

end Bonse
