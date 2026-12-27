import Solution.KyFan.Algebra
import Solution.KyFan.Deriv

open scoped BigOperators

namespace KyFan


theorem ky_fan_lower_eq {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i : Fin n, 0 < x i ∧ x i ≤ 1 / 2) :
    (kfH x / kfH (fun i => 1 - x i) = kfG x / kfG (fun i => 1 - x i) ↔
      ∀ i j : Fin n, x i = x j) := by
  classical
  let y : Fin n → ℝ := fun i => 1 - x i
  change kfH x / kfH y = kfG x / kfG y ↔ ∀ i j : Fin n, x i = x j
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hx_pos : ∀ i, 0 < x i := fun i => (hx i).1
  have hy_pos : ∀ i, 0 < y i := fun i => by dsimp [y]; linarith [(hx i).2]
  have hy_half : ∀ i, x i ≤ y i := fun i => by dsimp [y]; linarith [(hx i).2]
  let s : Fin n → ℝ := fun i => y i / x i
  have hs_pos : ∀ i, 0 < s i := fun i => div_pos (hy_pos i) (hx_pos i)
  have hs_ge_one : ∀ i, 1 ≤ s i := fun i => by
    dsimp [s]
    exact (one_le_div (hx_pos i)).mpr (hy_half i)
  let c : ℝ := kfG s
  have hc_pos : 0 < c := kfG_pos s hs_pos
  have hc_ge_one : 1 ≤ c := by
    have hprod_ge : 1 ≤ ∏ i : Fin n, s i :=
      Finset.one_le_prod₀ (fun i _ => hs_ge_one i)
    dsimp [c, kfG]
    exact Real.one_le_rpow hprod_ge (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hc_eq : c = kfG y / kfG x := by
    dsimp [c, s]
    exact kfG_div y x (fun i => le_of_lt (hy_pos i)) (fun i => le_of_lt (hx_pos i))
  have hG_ratio : kfG x / kfG y = c⁻¹ := by
    rw [hc_eq, inv_div]
  have hc_inv_le_one : c⁻¹ ≤ 1 := by
    rw [← one_div]
    exact (div_le_one hc_pos).mpr hc_ge_one
  have hmin2 : ∀ t ∈ Set.Ici c⁻¹,
      g2 c 1 ≤ g2 c t ∧ (g2 c t = g2 c 1 ↔ t = 1) := by
    apply strict_min_of_deriv_Ici (l := c⁻¹) (a := (1 : ℝ)) hc_inv_le_one
    · intro t ht
      have htpos : 0 < t := lt_of_lt_of_le (inv_pos.mpr hc_pos) ht
      exact hasDerivAt_g2_factor (c := c) htpos
    · intro t ht
      have htpos : 0 < t := lt_of_lt_of_le (inv_pos.mpr hc_pos) (le_of_lt ht.1)
      have hcu : 1 < c * t := by
        have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hc_pos)
        have hmul : c * c⁻¹ < c * t := mul_lt_mul_of_pos_left ht.1 hc_pos
        linarith
      have hden : 0 < t ^ 2 := pow_pos htpos 2
      have hnum : (t - 1) * (c * t - 1) < 0 :=
        mul_neg_of_neg_of_pos (by linarith [ht.2]) (by linarith)
      rw [div_eq_mul_inv]
      exact mul_neg_of_neg_of_pos hnum (inv_pos.mpr hden)
    · intro t ht
      have ht1 : (1 : ℝ) < t := ht
      have htpos : 0 < t := by linarith [ht1]
      have hcu : 1 < c * t := by
        have hle : t ≤ c * t := by
          simpa using mul_le_mul_of_nonneg_right hc_ge_one (le_of_lt htpos)
        linarith [ht1]
      have hden : 0 < t ^ 2 := pow_pos htpos 2
      have hnum : 0 < (t - 1) * (c * t - 1) :=
        mul_pos (by linarith [ht1]) (by linarith)
      rw [div_eq_mul_inv]
      exact mul_pos hnum (inv_pos.mpr hden)
  let t : Fin n → ℝ := fun i => s i / c
  have ht_pos : ∀ i, 0 < t i := fun i => div_pos (hs_pos i) hc_pos
  have ht_ge_inv : ∀ i, c⁻¹ ≤ t i := fun i => by
    dsimp [t]
    have h := div_le_div_of_nonneg_right (hs_ge_one i) (le_of_lt hc_pos)
    simpa [one_div] using h
  have hg2_nonneg : ∀ i, 0 ≤ g2 c (t i) := fun i => by
    have h := (hmin2 (t i) (ht_ge_inv i)).1
    rw [g2_self c] at h
    exact h
  have hg2_zero_iff : ∀ i, g2 c (t i) = 0 ↔ t i = 1 := fun i => by
    have h := (hmin2 (t i) (ht_ge_inv i)).2
    rw [g2_self c] at h
    exact h
  have hP_s_pos : 0 < ∏ i : Fin n, s i := Finset.prod_pos fun i _ => hs_pos i
  have hP_s_ne : (∏ i : Fin n, s i) ≠ 0 := ne_of_gt hP_s_pos
  have hc_pow : c ^ n = ∏ i : Fin n, s i := by
    dsimp [c, kfG]
    exact Real.rpow_inv_natCast_pow (le_of_lt hP_s_pos) (Nat.ne_of_gt hn)
  have hprod_t : ∏ i : Fin n, t i = 1 := by
    dsimp [t]
    have hdiv : (∏ i : Fin n, s i / c) =
        (∏ i : Fin n, s i) / (∏ i : Fin n, c) := by
      rw [Finset.prod_div_distrib]
    rw [hdiv]
    have hc_const : (∏ i : Fin n, c) = c ^ n := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hc_const, hc_pow]
    exact div_self hP_s_ne
  have hsum_log_t : ∑ i : Fin n, Real.log (t i) = 0 := by
    have h := Real.log_prod (s := Finset.univ) (f := t)
      (fun i _ => ne_of_gt (ht_pos i))
    rw [hprod_t, Real.log_one] at h
    exact h.symm
  let Sx : ℝ := ∑ i : Fin n, (x i)⁻¹
  let Sy : ℝ := ∑ i : Fin n, (y i)⁻¹
  have hSx_pos : 0 < Sx := by
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    dsimp [Sx]
    exact Finset.sum_pos (fun i _ => inv_pos.mpr (hx_pos i)) Finset.univ_nonempty
  have hSy_pos : 0 < Sy := by
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    dsimp [Sy]
    exact Finset.sum_pos (fun i _ => inv_pos.mpr (hy_pos i)) Finset.univ_nonempty
  have hs_eq : ∀ i : Fin n, s i = (x i)⁻¹ - 1 := by
    intro i
    dsimp [s, y]
    rw [sub_div, div_self (ne_of_gt (hx_pos i)), one_div]
  have hs_inv_eq : ∀ i : Fin n, (s i)⁻¹ = (y i)⁻¹ - 1 := by
    intro i
    have hyi_ne : y i ≠ 0 := ne_of_gt (hy_pos i)
    have hx_eq : x i = 1 - y i := by dsimp [y]; ring
    dsimp [s]
    rw [inv_div, hx_eq, sub_div, div_self hyi_ne, one_div]
  have hsum_s : ∑ i : Fin n, s i = Sx - (n : ℝ) := by
    dsimp only [Sx]
    simp_rw [hs_eq]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hsum_sinv : ∑ i : Fin n, (s i)⁻¹ = Sy - (n : ℝ) := by
    dsimp only [Sy]
    simp_rw [hs_inv_eq]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have ht_inv_eq : ∀ i : Fin n, (t i)⁻¹ = c * (s i)⁻¹ := by
    intro i
    dsimp [t]
    rw [inv_div, div_eq_mul_inv]
  have hsum_tinv : ∑ i : Fin n, (t i)⁻¹ = c * ∑ i : Fin n, (s i)⁻¹ := by
    simp_rw [ht_inv_eq]
    rw [← Finset.mul_sum]
  have hsum_t : ∑ i : Fin n, t i = (∑ i : Fin n, s i) / c := by
    dsimp [t]
    rw [← Finset.sum_div]
  have hsum_g2 : ∑ i : Fin n, g2 c (t i) = Sx - c * Sy := by
    have h1 : ∑ i : Fin n, c * (t i - 1) = (∑ i : Fin n, s i) - c * (n : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, hsum_t, mul_sub,
        mul_div_cancel₀ _ (ne_of_gt hc_pos)]
    have h2 : ∑ i : Fin n, (1 - (t i)⁻¹) =
        (n : ℝ) - c * ∑ i : Fin n, (s i)⁻¹ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hsum_tinv]
    have h3 : ∑ i : Fin n, (c + 1) * Real.log (t i) = 0 := by
      rw [← Finset.mul_sum, hsum_log_t, mul_zero]
    unfold g2
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, h3, hsum_s, hsum_sinv]
    ring
  have hsum_g2_nonneg : 0 ≤ ∑ i : Fin n, g2 c (t i) :=
    Finset.sum_nonneg fun i _ => hg2_nonneg i
  have hcSy_le : c * Sy ≤ Sx := by
    rw [hsum_g2] at hsum_g2_nonneg
    linarith
  have hkfHx : kfH x = (n : ℝ) / Sx := rfl
  have hkfHy : kfH y = (n : ℝ) / Sy := rfl
  have hH_ratio : kfH x / kfH y = Sy / Sx := by
    rw [hkfHx, hkfHy]
    exact div_div_same_num hnR
  have hH_eq : (kfH x / kfH y = kfG x / kfG y ↔ ∀ i j : Fin n, x i = x j) := by
    rw [hH_ratio, hG_ratio]
    have hratio_eq_mul : Sy / Sx = c⁻¹ ↔ c * Sy = Sx :=
      ratio_eq_inv_iff hSx_pos hc_pos
    have hsumzero_iff_mul : Sy / Sx = c⁻¹ ↔ ∑ i : Fin n, g2 c (t i) = 0 := by
      constructor
      · intro h
        have hm := hratio_eq_mul.mp h
        rw [hsum_g2]
        linarith
      · intro hzero
        apply hratio_eq_mul.mpr
        have hsumz := hzero
        rw [hsum_g2] at hsumz
        linarith
    have hsumzero_iff_t : ∑ i : Fin n, g2 c (t i) = 0 ↔ ∀ i : Fin n, t i = 1 := by
      constructor
      · intro hzero
        have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hg2_nonneg i)).mp hzero
        intro i
        exact (hg2_zero_iff i).mp (h i (Finset.mem_univ i))
      · intro hall
        exact Finset.sum_eq_zero (fun i _ => (hg2_zero_iff i).mpr (hall i))
    have ht_one_iff : (∀ i : Fin n, t i = 1) ↔ ∀ i : Fin n, s i = c := by
      constructor
      · intro ht i
        have h := ht i
        dsimp [t] at h
        exact (div_eq_one_iff_eq (ne_of_gt hc_pos)).mp h
      · intro hs i
        dsimp [t]
        rw [hs i]
        exact div_self (ne_of_gt hc_pos)
    have hs_all_iff_pair : (∀ i : Fin n, s i = c) ↔ ∀ i j : Fin n, x i = x j :=
      ratio_all_eq_iff (n := n) hn (x := x) (y := y) (s := s) (c := c)
        hx_pos hy_pos (fun i => rfl) (fun i => rfl) rfl
    exact hsumzero_iff_mul.trans
      (hsumzero_iff_t.trans (ht_one_iff.trans hs_all_iff_pair))
  exact hH_eq

end KyFan
