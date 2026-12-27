import Mathlib

open scoped BigOperators

namespace MinkowskiDet

lemma geom_mean_le_arith_mean_fin {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ)
    (hz : ∀ i, 0 ≤ z i) :
    (∏ i, z i) ^ ((n : ℝ)⁻¹) ≤ (∑ i, z i) / (n : ℝ) := by
  have hsum : (∑ i : Fin n, (1 : ℝ)) = (n : ℝ) := by simp
  have hpos : (0 : ℝ) < ∑ i : Fin n, (1 : ℝ) := by
    rw [hsum]
    exact_mod_cast hn
  have h := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin n))
    (fun _ => (1 : ℝ)) z (fun _ _ => zero_le_one) hpos (fun i _ => hz i)
  simpa [hsum] using h

lemma chrystal_prod {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) :
    1 + (∏ i, x i) ^ ((n : ℝ)⁻¹) ≤
      (∏ i, (1 + x i)) ^ ((n : ℝ)⁻¹) := by
  let y : Fin n → ℝ := fun i => (1 + x i)⁻¹
  have h1x : ∀ i, 0 < 1 + x i := fun i => by linarith [hx i]
  have hy0 : ∀ i, 0 ≤ y i := fun i => inv_nonneg.mpr (le_of_lt (h1x i))
  have hpoint : ∀ i, 1 - y i = x i * y i := by
    intro i
    have hx1 : 1 + x i ≠ 0 := ne_of_gt (h1x i)
    dsimp [y]
    calc 1 - (1 + x i)⁻¹
        = (1 + x i) * (1 + x i)⁻¹ - 1 * (1 + x i)⁻¹ := by
            rw [mul_inv_cancel₀ hx1, one_mul, one_mul]
      _ = ((1 + x i) - 1) * (1 + x i)⁻¹ := by rw [sub_mul]
      _ = x i * (1 + x i)⁻¹ := by ring
  have h1y0 : ∀ i, 0 ≤ 1 - y i := fun i => by
    rw [hpoint i]
    exact mul_nonneg (hx i) (hy0 i)
  have hA := geom_mean_le_arith_mean_fin hn y hy0
  have hB := geom_mean_le_arith_mean_fin hn (fun i => 1 - y i) h1y0
  have hsum_bound : (∏ i, y i) ^ ((n : ℝ)⁻¹) +
      (∏ i, 1 - y i) ^ ((n : ℝ)⁻¹) ≤ 1 := by
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsumy : (∑ i, y i) + (∑ i, (1 - y i)) = (n : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have hfun : ∀ i : Fin n, y i + (1 - y i) = 1 := fun i => by ring
      simp [hfun]
    calc (∏ i, y i) ^ ((n : ℝ)⁻¹) + (∏ i, 1 - y i) ^ ((n : ℝ)⁻¹)
        ≤ (∑ i, y i) / (n : ℝ) + (∑ i, (1 - y i)) / (n : ℝ) :=
          add_le_add hA hB
      _ = ((∑ i, y i) + (∑ i, (1 - y i))) / (n : ℝ) := by rw [add_div]
      _ = 1 := by rw [hsumy, div_self (ne_of_gt hnR)]
  have hyprod : (∏ i, y i) = (∏ i, (1 + x i))⁻¹ := by
    simp [y, Finset.prod_inv_distrib]
  have hprod1y : (∏ i, 1 - y i) = (∏ i, x i) * (∏ i, y i) := by
    calc (∏ i, 1 - y i) = ∏ i, (x i * y i) := by
          exact Finset.prod_congr rfl fun i _ => hpoint i
      _ = (∏ i, x i) * (∏ i, y i) := Finset.prod_mul_distrib
  let P : ℝ := ∏ i, (1 + x i)
  let Q : ℝ := ∏ i, x i
  have hPpos : 0 < P := by
    dsimp [P]
    exact Finset.prod_pos fun i _ => h1x i
  have hQnonneg : 0 ≤ Q := by
    dsimp [Q]
    exact Finset.prod_nonneg fun i _ => hx i
  have hbound : (P ^ ((n : ℝ)⁻¹))⁻¹ * (1 + Q ^ ((n : ℝ)⁻¹)) ≤ 1 := by
    have hb := hsum_bound
    rw [hprod1y, hyprod] at hb
    rw [Real.mul_rpow (z := ((n : ℝ)⁻¹)) hQnonneg
        (inv_nonneg.mpr (le_of_lt hPpos)),
      Real.inv_rpow (le_of_lt hPpos) ((n : ℝ)⁻¹)] at hb
    calc (P ^ ((n : ℝ)⁻¹))⁻¹ * (1 + Q ^ ((n : ℝ)⁻¹))
        = (P ^ ((n : ℝ)⁻¹))⁻¹ +
            Q ^ ((n : ℝ)⁻¹) * (P ^ ((n : ℝ)⁻¹))⁻¹ := by ring
      _ ≤ 1 := hb
  have hPe_pos : 0 < P ^ ((n : ℝ)⁻¹) := Real.rpow_pos_of_pos hPpos _
  change 1 + Q ^ ((n : ℝ)⁻¹) ≤ P ^ ((n : ℝ)⁻¹)
  calc 1 + Q ^ ((n : ℝ)⁻¹)
      = P ^ ((n : ℝ)⁻¹) *
          ((P ^ ((n : ℝ)⁻¹))⁻¹ * (1 + Q ^ ((n : ℝ)⁻¹))) := by
          rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hPe_pos), one_mul]
    _ ≤ P ^ ((n : ℝ)⁻¹) * 1 :=
          mul_le_mul_of_nonneg_left hbound (le_of_lt hPe_pos)
    _ = P ^ ((n : ℝ)⁻¹) := mul_one _

end MinkowskiDet
