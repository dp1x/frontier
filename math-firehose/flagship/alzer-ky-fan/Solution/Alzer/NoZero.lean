import Solution.Alzer.NoZeroAux

open scoped BigOperators

namespace Alzer

theorem no_zero {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 < x i ∧ x i ≤ 1 / 2)
    {z : Fin n → ℝ} (hzK : z ∈ K x) (hzmin : IsMinOn F (K x) z) :
    ∀ i, 0 < z i := by
  classical
  intro i0
  by_contra hnot
  have hzi0_eq : z i0 = 0 := by
    have hle : z i0 ≤ 0 := le_of_not_gt hnot
    exact le_antisymm hle (hzK.1 i0).1
  let Sx : ℝ := ∑ i : Fin n, x i
  have hSx_pos : 0 < Sx := by
    dsimp [Sx]
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Finset.sum_pos (fun i _ => (hx i).1) Finset.univ_nonempty
  have hsum_z : ∑ i : Fin n, z i = Sx := by
    dsimp [Sx]
    exact hzK.2
  have hexj : ∃ j : Fin n, 0 < z j := by
    by_contra hnone
    have hall : ∀ j : Fin n, z j = 0 := by
      intro j
      have hle : z j ≤ 0 := le_of_not_gt (fun hj => hnone ⟨j, hj⟩)
      exact le_antisymm hle (hzK.1 j).1
    have hzero : (∑ j : Fin n, z j) = 0 := Finset.sum_eq_zero fun j _ => hall j
    linarith [hsum_z, hSx_pos, hzero]
  obtain ⟨j, hzj_pos⟩ := hexj
  have hzj_ne : z j ≠ 0 := ne_of_gt hzj_pos
  let Z : Finset (Fin n) := Finset.univ.filter (fun k => z k = 0)
  let N : Finset (Fin n) := Finset.univ.filter (fun k => z k ≠ 0)
  let r : ℕ := Z.card
  have hi0_mem_Z : i0 ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hzi0_eq⟩
  have hj_mem_N : j ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hzj_ne⟩
  have hr_pos : 0 < r := Finset.card_pos.mpr ⟨i0, hi0_mem_Z⟩
  have hr_lt : r < n := by
    have hsubset : Z ⊆ Finset.univ.erase j := by
      intro k hk
      have hk0 : z k = 0 := (Finset.mem_filter.mp hk).2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ k⟩
      intro hkj
      subst hkj
      exact hzj_ne hk0
    have hc := Finset.card_le_card hsubset
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin] at hc
    dsimp [r]
    omega
  have hnRpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrR_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hrR_lt : (r : ℝ) < (n : ℝ) := by exact_mod_cast hr_lt
  have hrR_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
  let q : ℝ := (r : ℝ) * (n : ℝ)⁻¹
  have hq_lt_one : q < 1 := by
    dsimp [q]
    rw [← div_eq_mul_inv]
    exact (div_lt_one hnRpos).mpr hrR_lt
  let p0 : ℝ := 1 - q
  have hp0_pos : 0 < p0 := by
    dsimp [p0]
    linarith
  let M : ℝ := nzM z j
  have hM_pos : 0 < M := by
    dsimp [M]
    refine Finset.prod_pos ?_
    intro k hk
    have hk_mem : k ∈ N := (Finset.mem_erase.mp hk).2
    have hk_ne : z k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
    exact lt_of_le_of_ne (hzK.1 k).1 (Ne.symm hk_ne)
  let c1 : ℝ := nzC z j
  have hbase_pos : 0 < (z j / 2) * M := mul_pos (half_pos hzj_pos) hM_pos
  have hc1_pos : 0 < c1 := by
    simpa [c1, nzC, M] using Real.rpow_pos_of_pos hbase_pos ((n : ℝ)⁻¹)
  let Aε : ℝ := c1 / (4 * (r : ℝ))
  have hAε_pos : 0 < Aε := by
    dsimp [Aε]
    exact div_pos hc1_pos (by linarith [hrR_pos])
  have hAε_nonneg : 0 ≤ Aε := le_of_lt hAε_pos
  let ε1 : ℝ := Aε ^ p0⁻¹
  have hε1_pos : 0 < ε1 := Real.rpow_pos_of_pos hAε_pos _
  let ε2 : ℝ := z j / (2 * (r : ℝ))
  have hε2_pos : 0 < ε2 := by
    dsimp [ε2]
    exact div_pos hzj_pos (by linarith [hrR_pos])
  let ε : ℝ := min ε2 ε1
  have hε_pos : 0 < ε := lt_min hε2_pos hε1_pos
  have hε_le_ε2 : ε ≤ ε2 := min_le_left _ _
  have hε_le_ε1 : ε ≤ ε1 := min_le_right _ _
  have hrε_le : (r : ℝ) * ε ≤ z j / 2 := by
    have h := mul_le_mul_of_nonneg_left hε_le_ε2 (le_of_lt hrR_pos)
    have hcancel : (r : ℝ) * (z j / (2 * (r : ℝ))) = z j / 2 := by
      field_simp [ne_of_gt hrR_pos]
    linarith [h, hcancel]
  have hε_le_half : ε ≤ 1 / 2 := by
    have hzj_half : z j ≤ 1 / 2 := (hzK.1 j).2
    have h1 : (r : ℝ) * ε ≤ 1 / 4 := by linarith
    have h2 : ε ≤ (r : ℝ) * ε := by
      have hnonneg : 0 ≤ ((r : ℝ) - 1) * ε :=
        mul_nonneg (sub_nonneg.mpr hrR_ge1) (le_of_lt hε_pos)
      nlinarith [hnonneg]
    linarith
  have hε_p0_le : ε ^ p0 ≤ Aε := by
    have hle : ε ^ p0 ≤ ε1 ^ p0 :=
      Real.rpow_le_rpow (le_of_lt hε_pos) hε_le_ε1 (le_of_lt hp0_pos)
    have heq : ε1 ^ p0 = Aε := by
      dsimp [ε1]
      exact Real.rpow_inv_rpow hAε_nonneg (ne_of_gt hp0_pos)
    linarith [hle, heq]
  have hqadd : q + p0 = 1 := by dsimp [q, p0]; ring
  have hε_split : ε = ε ^ q * ε ^ p0 := by
    calc
      ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
      _ = ε ^ (q + p0) := congrArg (fun e => ε ^ e) hqadd.symm
      _ = ε ^ q * ε ^ p0 := Real.rpow_add hε_pos q p0
  have hεq_pos : 0 < ε ^ q := Real.rpow_pos_of_pos hε_pos q
  have hprod_le_pow : ε ^ q * ε ^ p0 ≤ ε ^ q * Aε :=
    mul_le_mul_of_nonneg_left hε_p0_le (le_of_lt hεq_pos)
  have h4le : 4 * (r : ℝ) * ε ≤ c1 * ε ^ q := by
    have h1 : 4 * (r : ℝ) * ε = 4 * (r : ℝ) * (ε ^ q * ε ^ p0) := by
      rw [← hε_split]
    have h2 : 4 * (r : ℝ) * (ε ^ q * ε ^ p0) ≤ 4 * (r : ℝ) * (ε ^ q * Aε) :=
      mul_le_mul_of_nonneg_left hprod_le_pow (mul_nonneg (by norm_num) (le_of_lt hrR_pos))
    have h3 : 4 * (r : ℝ) * (ε ^ q * Aε) = c1 * ε ^ q := by
      dsimp [Aε]
      field_simp [ne_of_gt hrR_pos]
    linarith [h1, h2, h3]
  have hu_pos : 0 < 2 * (r : ℝ) * ε :=
    mul_pos (mul_pos (by norm_num) hrR_pos) hε_pos
  have hu_lt : 2 * (r : ℝ) * ε < c1 * ε ^ q := by nlinarith [h4le, hu_pos]
  exact no_zero_finish hn x hzK hzmin j hzj_pos r hr_pos (by rfl)
    ε hε_pos hrε_le hε_le_half q (by rfl) (by simpa [c1] using hu_lt)

end Alzer
