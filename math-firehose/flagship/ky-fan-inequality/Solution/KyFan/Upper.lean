import Solution.KyFan.Deriv

open scoped BigOperators

namespace KyFan

theorem ky_fan_upper {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i : Fin n, 0 < x i ∧ x i ≤ 1 / 2) :
    (kfG x / kfG (fun i => 1 - x i) ≤ kfA x / kfA (fun i => 1 - x i)) ∧
    (kfG x / kfG (fun i => 1 - x i) = kfA x / kfA (fun i => 1 - x i) ↔
      ∀ i j : Fin n, x i = x j) := by
  classical
  let y : Fin n → ℝ := fun i => 1 - x i
  change (kfG x / kfG y ≤ kfA x / kfA y) ∧
    (kfG x / kfG y = kfA x / kfA y ↔ ∀ i j : Fin n, x i = x j)
  have hnRpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnR : (n : ℝ) ≠ 0 := ne_of_gt hnRpos
  have hx_pos : ∀ i, 0 < x i := fun i => (hx i).1
  have hy_pos : ∀ i, 0 < y i := fun i => by dsimp [y]; linarith [(hx i).2]
  have hx_prod_pos : 0 < ∏ i : Fin n, x i := Finset.prod_pos fun i _ => hx_pos i
  have hy_prod_pos : 0 < ∏ i : Fin n, y i := Finset.prod_pos fun i _ => hy_pos i
  have hGx_pos : 0 < kfG x := kfG_pos x hx_pos
  have hGy_pos : 0 < kfG y := kfG_pos y hy_pos
  have ha_pos : 0 < kfA x := kfA_pos hn x hx_pos
  have ha_le : kfA x ≤ 1 / 2 := by
    unfold kfA
    rw [div_le_iff₀ hnRpos]
    have h' : ∑ i : Fin n, x i ≤ (1 / 2 : ℝ) * (n : ℝ) := by
      calc
        ∑ i : Fin n, x i ≤ ∑ _i : Fin n, (1 / 2 : ℝ) :=
          Finset.sum_le_sum fun i _ => (hx i).2
        _ = (1 / 2 : ℝ) * (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    exact h'
  let a : ℝ := kfA x
  have ha0 : 0 < a := ha_pos
  have ha_le_half : a ≤ 1 / 2 := ha_le
  have ha1 : a < 1 := by linarith
  have hmin1 : ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2),
      g1 a a ≤ g1 a t ∧ (g1 a t = g1 a a ↔ t = a) := by
    apply strict_min_of_deriv_Ioc (l := (0 : ℝ)) (a := a) (r := (1 / 2 : ℝ))
      ha0 ha_le_half
    · intro t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := by linarith [ht.2]
      exact hasDerivAt_g1_factor ha0 ha1 ht0 ht1
    · intro t ht
      have ht0 : 0 < t := ht.1
      have hnum : 0 < 1 - a - t := by linarith [ha_le_half, ht.2]
      have hden : 0 < a * (1 - a) * t * (1 - t) := by
        have h1a : 0 < 1 - a := by linarith
        have h1t : 0 < 1 - t := by linarith [ht.2]
        exact mul_pos (mul_pos (mul_pos ha0 h1a) ht0) h1t
      rw [div_eq_mul_inv]
      have hprod : (t - a) * (1 - a - t) < 0 :=
        mul_neg_of_neg_of_pos (by linarith [ht.2]) hnum
      exact mul_neg_of_neg_of_pos hprod (inv_pos.mpr hden)
    · intro t ht
      have hnum : 0 < 1 - a - t := by linarith [ha_le_half, ht.2]
      have hden : 0 < a * (1 - a) * t * (1 - t) := by
        have h1a : 0 < 1 - a := by linarith
        have h1t : 0 < 1 - t := by linarith [ht.2]
        have ht0pos : 0 < t := lt_trans ha0 ht.1
        exact mul_pos (mul_pos (mul_pos ha0 h1a) ht0pos) h1t
      rw [div_eq_mul_inv]
      have hprod : 0 < (t - a) * (1 - a - t) :=
        mul_pos (by linarith [ht.1]) hnum
      exact mul_pos hprod (inv_pos.mpr hden)
  have hg1_nonneg : ∀ i, 0 ≤ g1 a (x i) := fun i => by
    have hxi : x i ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨(hx i).1, (hx i).2⟩
    have h := (hmin1 (x i) hxi).1
    rw [g1_self ha0 ha1] at h
    exact h
  have hg1_zero_iff : ∀ i, g1 a (x i) = 0 ↔ x i = a := fun i => by
    have hxi : x i ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨(hx i).1, (hx i).2⟩
    have h := (hmin1 (x i) hxi).2
    rw [g1_self ha0 ha1] at h
    exact h
  have hna : (n : ℝ) * a = ∑ i : Fin n, x i := by
    dsimp [a, kfA]
    exact mul_div_cancel₀ _ hnR
  have hsum_g1 : ∑ i : Fin n, g1 a (x i)
      = (n : ℝ) * Real.log (a / (1 - a))
        - (∑ i : Fin n, Real.log (x i) - ∑ i : Fin n, Real.log (1 - x i)) := by
    unfold g1
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hna, sub_self, mul_zero, add_zero, Finset.sum_sub_distrib]
  have hlogG_mul : (n : ℝ) * Real.log (kfG x / kfG y)
      = ∑ i : Fin n, Real.log (x i) - ∑ i : Fin n, Real.log (1 - x i) := by
    have hPx : Real.log (∏ i : Fin n, x i) = ∑ i : Fin n, Real.log (x i) :=
      Real.log_prod fun i _ => ne_of_gt (hx_pos i)
    have hPy : Real.log (∏ i : Fin n, y i) = ∑ i : Fin n, Real.log (1 - x i) := by
      dsimp [y]
      exact Real.log_prod fun i _ => ne_of_gt (hy_pos i)
    have hlogGx : Real.log (kfG x) = (n : ℝ)⁻¹ * Real.log (∏ i : Fin n, x i) := by
      unfold kfG
      exact Real.log_rpow hx_prod_pos _
    have hlogGy : Real.log (kfG y) = (n : ℝ)⁻¹ * Real.log (∏ i : Fin n, y i) := by
      unfold kfG
      exact Real.log_rpow hy_prod_pos _
    have hlog_ratio : Real.log (kfG x / kfG y)
        = Real.log (kfG x) - Real.log (kfG y) :=
      Real.log_div (ne_of_gt hGx_pos) (ne_of_gt hGy_pos)
    rw [hlog_ratio, hlogGx, hlogGy, hPx, hPy]
    have hninv : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hnR
    calc
      (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i, Real.log (x i)
          - (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (1 - x i))
          = ((n : ℝ) * (n : ℝ)⁻¹)
            * (∑ i, Real.log (x i) - ∑ i : Fin n, Real.log (1 - x i)) := by ring
      _ = ∑ i : Fin n, Real.log (x i) - ∑ i : Fin n, Real.log (1 - x i) := by
        rw [hninv, one_mul]
  have hsum_g1_nonneg : 0 ≤ ∑ i : Fin n, g1 a (x i) :=
    Finset.sum_nonneg fun i _ => hg1_nonneg i
  have hlog_le : Real.log (kfG x / kfG y) ≤ Real.log (a / (1 - a)) := by
    rw [hsum_g1] at hsum_g1_nonneg
    rw [← hlogG_mul] at hsum_g1_nonneg
    have hmul : (n : ℝ) * Real.log (kfG x / kfG y)
        ≤ (n : ℝ) * Real.log (a / (1 - a)) := by linarith
    have hmul' : Real.log (kfG x / kfG y) * (n : ℝ)
        ≤ Real.log (a / (1 - a)) * (n : ℝ) := by nlinarith [hmul]
    exact (mul_le_mul_iff_left₀ hnRpos).mp hmul'
  have hratio_pos : 0 < kfG x / kfG y := div_pos hGx_pos hGy_pos
  have ha_ratio_pos : 0 < a / (1 - a) := div_pos ha0 (by linarith)
  have hAy : kfA y = 1 - a := by
    dsimp [y, a]
    exact kfA_one_sub hnR x
  have hG_le : kfG x / kfG y ≤ kfA x / kfA y := by
    have h1 : kfG x / kfG y ≤ a / (1 - a) :=
      (Real.log_le_log_iff hratio_pos ha_ratio_pos).mp hlog_le
    rw [hAy]
    exact h1
  have hG_eq : kfG x / kfG y = kfA x / kfA y ↔ ∀ i j : Fin n, x i = x j := by
    have hsum_eq_zero_iff : ∑ i : Fin n, g1 a (x i) = 0 ↔ ∀ i : Fin n, x i = a := by
      constructor
      · intro hzero
        have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hg1_nonneg i)).mp hzero
        intro i
        exact (hg1_zero_iff i).mp (h i (Finset.mem_univ i))
      · intro hall
        exact Finset.sum_eq_zero (fun i _ => (hg1_zero_iff i).mpr (hall i))
    have hlog_eq_iff_zero :
        Real.log (kfG x / kfG y) = Real.log (a / (1 - a)) ↔
          ∑ i : Fin n, g1 a (x i) = 0 := by
      have hsum_formula : ∑ i : Fin n, g1 a (x i)
          = (n : ℝ) * (Real.log (a / (1 - a)) - Real.log (kfG x / kfG y)) := by
        rw [hsum_g1, ← hlogG_mul]
        ring
      rw [hsum_formula, mul_eq_zero]
      constructor
      · intro hlog
        right
        linarith
      · intro h
        rcases h with hn0 | hdiff
        · exact absurd hn0 hnR
        · linarith
    have hratio_eq_iff_log :
        kfG x / kfG y = a / (1 - a) ↔
          Real.log (kfG x / kfG y) = Real.log (a / (1 - a)) := by
      constructor
      · intro h
        rw [h]
      · intro hlog
        exact Real.log_injOn_pos hratio_pos ha_ratio_pos hlog
    have hconst : (∀ i : Fin n, x i = a) ↔ ∀ i j : Fin n, x i = x j := by
      constructor
      · intro h i j
        rw [h i, h j]
      · intro h i
        let i0 : Fin n := ⟨0, hn⟩
        have hsum_i0 : (n : ℝ) * x i0 = ∑ j : Fin n, x j := by
          calc
            (n : ℝ) * x i0 = ∑ _j : Fin n, x i0 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ = ∑ j : Fin n, x j := by
              exact Finset.sum_congr rfl fun j _ => (h j i0).symm
        have hxi0_a : x i0 = a := by
          dsimp [a, kfA]
          rw [← hsum_i0, mul_comm (n : ℝ) (x i0)]
          exact (mul_div_cancel_right₀ (x i0) hnR).symm
        exact (h i i0).trans hxi0_a
    have hratio_eq_iff_ratio :
        kfG x / kfG y = a / (1 - a) ↔ ∀ i j : Fin n, x i = x j :=
      hratio_eq_iff_log.trans (hlog_eq_iff_zero.trans (hsum_eq_zero_iff.trans hconst))
    constructor
    · intro heq
      apply hratio_eq_iff_ratio.mp
      rw [hAy] at heq
      exact heq
    · intro hpair
      have h2 := hratio_eq_iff_ratio.mpr hpair
      rw [hAy]
      exact h2
  exact ⟨hG_le, hG_eq⟩

end KyFan
