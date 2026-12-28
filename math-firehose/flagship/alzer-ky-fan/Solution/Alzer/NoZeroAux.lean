import Solution.Alzer.Helpers

open scoped BigOperators

namespace Alzer

noncomputable def nzM {n : ℕ} (z : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∏ k ∈ ((Finset.univ : Finset (Fin n)).filter (fun k => z k ≠ 0)).erase j, z k

noncomputable def nzC {n : ℕ} (z : Fin n → ℝ) (j : Fin n) : ℝ :=
  ((z j / 2) * nzM z j) ^ ((n : ℝ)⁻¹)

theorem no_zero_finish {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    {z : Fin n → ℝ} (hzK : z ∈ K x) (hzmin : IsMinOn F (K x) z)
    (j : Fin n) (hzj_pos : 0 < z j) (r : ℕ) (hr_pos : 0 < r)
    (hr_card : r = (Finset.univ.filter (fun k : Fin n => z k = 0)).card)
    (ε : ℝ) (hε_pos : 0 < ε) (hrε_le : (r : ℝ) * ε ≤ z j / 2)
    (hε_le_half : ε ≤ 1 / 2) (q : ℝ) (hq : q = (r : ℝ) * (n : ℝ)⁻¹)
    (hu_lt : 2 * (r : ℝ) * ε < nzC z j * ε ^ q) : False := by
  classical
  have hrR_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hnRpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let Z : Finset (Fin n) := Finset.univ.filter (fun k => z k = 0)
  let N : Finset (Fin n) := Finset.univ.filter (fun k => z k ≠ 0)
  let M : ℝ := nzM z j
  have hM_pos : 0 < M := by
    dsimp [M, nzM]
    refine Finset.prod_pos ?_
    intro k hk
    have hk_mem : k ∈ N := (Finset.mem_erase.mp hk).2
    have hk_ne : z k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
    exact lt_of_le_of_ne (hzK.1 k).1 (Ne.symm hk_ne)
  have hbase_pos : 0 < (z j / 2) * M := mul_pos (half_pos hzj_pos) hM_pos
  have hzj_ne : z j ≠ 0 := ne_of_gt hzj_pos
  have hj_mem_N : j ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hzj_ne⟩
  have hsum_z : ∑ i : Fin n, z i = ∑ i : Fin n, x i := hzK.2
  have hzhalf : ∀ k, z k ≤ 1 / 2 := fun k => (hzK.1 k).2
  let z' : Fin n → ℝ := fun k =>
    if z k = 0 then ε else if k = j then z j - (r : ℝ) * ε else z k
  have hZ_eval : ∀ k ∈ Z, z' k = ε := by
    intro k hk
    have hk0 : z k = 0 := (Finset.mem_filter.mp hk).2
    simp [z', hk0]
  have hN_erase_eval : ∀ k ∈ N.erase j, z' k = z k := by
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hkmem : k ∈ N := (Finset.mem_erase.mp hk).2
    have hkne : z k ≠ 0 := (Finset.mem_filter.mp hkmem).2
    simp [z', hkne, hkj]
  have hj_eval : z' j = z j - (r : ℝ) * ε := by
    simp [z', hzj_ne]
  have hz'K : z' ∈ K x := by
    constructor
    · intro k
      by_cases hk0 : z k = 0
      · have hzk' : z' k = ε := by simp [z', hk0]
        rw [hzk']
        constructor <;> linarith [hε_pos, hε_le_half]
      · by_cases hkj : k = j
        · subst hkj
          have hzk' : z' k = z k - (r : ℝ) * ε := by simp [z', hk0]
          rw [hzk']
          have hlow : 0 < z k / 2 := half_pos hzj_pos
          have hhigh : z k - (r : ℝ) * ε ≤ 1 / 2 := by
            linarith [(hzK.1 k).2, mul_nonneg (le_of_lt hrR_pos) (le_of_lt hε_pos)]
          exact ⟨by linarith [hrε_le, hlow], hhigh⟩
        · have hzk' : z' k = z k := by simp [z', hk0, hkj]
          rw [hzk']
          exact hzK.1 k
    · have hsumZ' : (∑ k ∈ Z, z' k) = (r : ℝ) * ε := by
        calc
          (∑ k ∈ Z, z' k) = ∑ _k ∈ Z, ε := by
            refine Finset.sum_congr rfl fun k hk => hZ_eval k hk
          _ = (r : ℝ) * ε := by
            rw [Finset.sum_const, nsmul_eq_mul, ← hr_card]
      have hsumN' : (∑ k ∈ N, z' k) =
          (z j - (r : ℝ) * ε) + ∑ k ∈ N.erase j, z k := by
        have hsplit := Finset.add_sum_erase N z' hj_mem_N
        rw [← hsplit, hj_eval]
        have hrest : (∑ k ∈ N.erase j, z' k) = ∑ k ∈ N.erase j, z k :=
          Finset.sum_congr rfl fun k hk => hN_erase_eval k hk
        rw [hrest]
      have hsumZ0 : (∑ k ∈ Z, z k) = 0 :=
        Finset.sum_eq_zero fun k hk => (Finset.mem_filter.mp hk).2
      have hsumN : z j + ∑ k ∈ N.erase j, z k = ∑ k ∈ N, z k :=
        Finset.add_sum_erase N z hj_mem_N
      have hsum_split : (∑ k ∈ Z, z k) + (∑ k ∈ N, z k) = ∑ k : Fin n, z k := by
        simpa [Z, N] using Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun k => z k = 0) (fun k => z k)
      have hsum_split' : (∑ k ∈ Z, z' k) + (∑ k ∈ N, z' k) = ∑ k : Fin n, z' k := by
        simpa [Z, N] using Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun k => z k = 0) (fun k => z' k)
      rw [← hsum_z, ← hsum_split, ← hsum_split']
      rw [hsumZ', hsumN', hsumZ0]
      have hlin : (r : ℝ) * ε + (z j - (r : ℝ) * ε + ∑ k ∈ N.erase j, z k) =
          z j + ∑ k ∈ N.erase j, z k := by ring
      rw [hlin, ← hsumN, zero_add]
  have hprodZ' : (∏ k ∈ Z, z' k) = ε ^ r := by
    calc
      (∏ k ∈ Z, z' k) = ∏ _k ∈ Z, ε := by
        refine Finset.prod_congr rfl fun k hk => hZ_eval k hk
      _ = ε ^ r := by
        rw [Finset.prod_const, ← hr_card]
  have hprodN' : (∏ k ∈ N, z' k) = (z j - (r : ℝ) * ε) * M := by
    have hsplit := Finset.mul_prod_erase N z' hj_mem_N
    rw [← hsplit, hj_eval]
    have hrest : (∏ k ∈ N.erase j, z' k) = M := by
      dsimp [M]
      refine Finset.prod_congr rfl fun k hk => hN_erase_eval k hk
    rw [hrest]
  have hprod_split' : (∏ k ∈ Z, z' k) * (∏ k ∈ N, z' k) = ∏ k : Fin n, z' k := by
    simpa [Z, N] using Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun k => z k = 0) (fun k => z' k)
  have hPz' : (∏ k : Fin n, z' k) = ε ^ r * (z j - (r : ℝ) * ε) * M := by
    rw [← hprod_split', hprodZ', hprodN']
    ring
  have hPz'_ge : ε ^ r * ((z j / 2) * M) ≤ ∏ k : Fin n, z' k := by
    rw [hPz']
    have hsub : z j / 2 ≤ z j - (r : ℝ) * ε := by linarith [hrε_le]
    have hεr_nonneg : 0 ≤ ε ^ r := pow_nonneg (le_of_lt hε_pos) r
    have hMul : ε ^ r * ((z j / 2) * M) ≤ ε ^ r * ((z j - (r : ℝ) * ε) * M) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hsub (le_of_lt hM_pos)) hεr_nonneg
    calc
      ε ^ r * ((z j / 2) * M) ≤ ε ^ r * ((z j - (r : ℝ) * ε) * M) := hMul
      _ = ε ^ r * (z j - (r : ℝ) * ε) * M := by ring
  have hbase_nonneg : 0 ≤ ε ^ r * ((z j / 2) * M) :=
    mul_nonneg (pow_nonneg (le_of_lt hε_pos) r) (le_of_lt hbase_pos)
  have hp_nonneg : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hbase_rpow : (ε ^ r * ((z j / 2) * M)) ^ ((n : ℝ)⁻¹) = nzC z j * ε ^ q := by
    rw [Real.mul_rpow (pow_nonneg (le_of_lt hε_pos) r) (le_of_lt hbase_pos)]
    have hεpow : (ε ^ r) ^ ((n : ℝ)⁻¹) = ε ^ q := by
      rw [hq, ← Real.rpow_natCast ε r]
      exact (Real.rpow_mul hε_pos.le (r : ℝ) ((n : ℝ)⁻¹)).symm
    rw [hεpow]
    change ε ^ q * ((z j / 2) * M) ^ ((n : ℝ)⁻¹) =
      ((z j / 2) * M) ^ ((n : ℝ)⁻¹) * ε ^ q
    ring
  have hLower : nzC z j * ε ^ q ≤ akG z' := by
    have hstep : (ε ^ r * ((z j / 2) * M)) ^ ((n : ℝ)⁻¹) ≤ akG z' := by
      simpa [akG] using Real.rpow_le_rpow hbase_nonneg hPz'_ge hp_nonneg
    rw [hbase_rpow] at hstep
    exact hstep
  have hz'_ge_z_of_ne : ∀ k, k ≠ j → z k ≤ z' k := by
    intro k hkj
    by_cases hk0 : z k = 0
    · have hzk' : z' k = ε := by simp [z', hk0]
      rw [hzk', hk0]
      exact le_of_lt hε_pos
    · have hzk' : z' k = z k := by simp [z', hk0, hkj]
      rw [hzk']
  have hA_le_B : (∏ k ∈ Finset.univ.erase j, (1 - z' k)) ≤
      ∏ k ∈ Finset.univ.erase j, (1 - z k) := by
    refine Finset.prod_le_prod₀ (fun k _ => ?_) fun k hk => ?_
    · have := (hz'K.1 k).2
      linarith
    · have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hle := hz'_ge_z_of_ne k hkj
      linarith
  have hj_bound : 1 - z' j ≤ (1 - z j) * (1 + 2 * (r : ℝ) * ε) := by
    rw [hj_eval]
    have hzj_half : z j ≤ 1 / 2 := (hzK.1 j).2
    have hεr_nonneg : 0 ≤ (r : ℝ) * ε := mul_nonneg (le_of_lt hrR_pos) (le_of_lt hε_pos)
    have hfactor : 1 ≤ 2 * (1 - z j) := by linarith
    have hmul : (r : ℝ) * ε ≤ 2 * ((r : ℝ) * ε) * (1 - z j) := by
      have h := mul_le_mul_of_nonneg_left hfactor hεr_nonneg
      nlinarith [h]
    nlinarith [hmul]
  have hA_nonneg : 0 ≤ ∏ k ∈ Finset.univ.erase j, (1 - z k) :=
    Finset.prod_nonneg fun k _ => by
      have := (hzK.1 k).2
      linarith
  have hprod1_le : (∏ k : Fin n, (1 - z' k)) ≤
      (1 + 2 * (r : ℝ) * ε) * ∏ k : Fin n, (1 - z k) := by
    have hsplit' := Finset.mul_prod_erase Finset.univ (fun k => 1 - z' k) (Finset.mem_univ j)
    have hsplit := Finset.mul_prod_erase Finset.univ (fun k => 1 - z k) (Finset.mem_univ j)
    rw [← hsplit', ← hsplit]
    have hstep1 : (1 - z' j) * (∏ k ∈ Finset.univ.erase j, (1 - z' k)) ≤
        (1 - z' j) * (∏ k ∈ Finset.univ.erase j, (1 - z k)) :=
      mul_le_mul_of_nonneg_left hA_le_B (by linarith [(hz'K.1 j).2])
    have hstep2 : (1 - z' j) * (∏ k ∈ Finset.univ.erase j, (1 - z k)) ≤
        ((1 - z j) * (1 + 2 * (r : ℝ) * ε)) *
          (∏ k ∈ Finset.univ.erase j, (1 - z k)) :=
      mul_le_mul_of_nonneg_right hj_bound hA_nonneg
    calc
      (1 - z' j) * (∏ k ∈ Finset.univ.erase j, (1 - z' k))
          ≤ (1 - z' j) * (∏ k ∈ Finset.univ.erase j, (1 - z k)) := hstep1
      _ ≤ ((1 - z j) * (1 + 2 * (r : ℝ) * ε)) *
            (∏ k ∈ Finset.univ.erase j, (1 - z k)) := hstep2
      _ = (1 + 2 * (r : ℝ) * ε) * ((1 - z j) * ∏ k ∈ Finset.univ.erase j, (1 - z k)) := by
        ring
  have hP1'_nonneg : 0 ≤ ∏ k : Fin n, (1 - z' k) :=
    Finset.prod_nonneg fun k _ => by linarith [(hz'K.1 k).2]
  have hP1_nonneg : 0 ≤ ∏ k : Fin n, (1 - z k) :=
    Finset.prod_nonneg fun k _ => by linarith [(hzK.1 k).2]
  have hu_nonneg : 0 ≤ 2 * (r : ℝ) * ε := by positivity
  have hbase1_ge1 : 1 ≤ 1 + 2 * (r : ℝ) * ε := by linarith
  have hp_le_one : (n : ℝ)⁻¹ ≤ 1 := by
    by_contra hnot
    have hgt : 1 < (n : ℝ)⁻¹ := lt_of_not_ge hnot
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hn
    have hmul := mul_lt_mul_of_pos_left hgt hnRpos
    have hninv : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hnRpos)
    nlinarith [hmul, hninv, hn_ge1]
  have hpow_lin : (1 + 2 * (r : ℝ) * ε) ^ ((n : ℝ)⁻¹) ≤ 1 + 2 * (r : ℝ) * ε := by
    have h := Real.rpow_le_rpow_of_exponent_le hbase1_ge1 hp_le_one
    simpa [Real.rpow_one] using h
  have hAk1_nonneg : 0 ≤ akG (fun i => 1 - z i) :=
    le_of_lt (akG_pos (fun i => 1 - z i) (fun i => by linarith [(hzK.1 i).2]))
  have hAk1_le_one : akG (fun i => 1 - z i) ≤ 1 :=
    akG_le_one (fun i => 1 - z i)
      (fun i => by linarith [(hzK.1 i).2]) (fun i => by linarith [(hzK.1 i).1])
  have hAk1_le : akG (fun i => 1 - z' i) ≤
      (1 + 2 * (r : ℝ) * ε) ^ ((n : ℝ)⁻¹) * akG (fun i => 1 - z i) := by
    have h := Real.rpow_le_rpow hP1'_nonneg hprod1_le hp_nonneg
    calc
      akG (fun i => 1 - z' i) = (∏ k : Fin n, (1 - z' k)) ^ ((n : ℝ)⁻¹) := rfl
      _ ≤ ((1 + 2 * (r : ℝ) * ε) * (∏ k : Fin n, (1 - z k))) ^ ((n : ℝ)⁻¹) := h
      _ = (1 + 2 * (r : ℝ) * ε) ^ ((n : ℝ)⁻¹) *
            (∏ k : Fin n, (1 - z k)) ^ ((n : ℝ)⁻¹) := by
            rw [Real.mul_rpow (by linarith) hP1_nonneg]
      _ = (1 + 2 * (r : ℝ) * ε) ^ ((n : ℝ)⁻¹) * akG (fun i => 1 - z i) := rfl
  have hAk1_le_lin : akG (fun i => 1 - z' i) ≤
      (1 + 2 * (r : ℝ) * ε) * akG (fun i => 1 - z i) :=
    le_trans hAk1_le (mul_le_mul_of_nonneg_right hpow_lin hAk1_nonneg)
  have hUpperDiff : akG (fun i => 1 - z' i) - akG (fun i => 1 - z i) ≤
      2 * (r : ℝ) * ε := by
    have h2 : (2 * (r : ℝ) * ε) * akG (fun i => 1 - z i) ≤ 2 * (r : ℝ) * ε := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left hAk1_le_one hu_nonneg
    nlinarith [hAk1_le_lin, h2]
  have hZ_card_pos : 0 < Z.card := by
    rw [← hr_card]
    exact hr_pos
  obtain ⟨i0, hi0Z⟩ := Finset.card_pos.mp hZ_card_pos
  have hprod_z_zero : (∏ k : Fin n, z k) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i0) (Finset.mem_filter.mp hi0Z).2
  have hakGz0 : akG z = 0 := by
    unfold akG
    rw [hprod_z_zero]
    exact Real.zero_rpow (inv_ne_zero (by exact_mod_cast Nat.ne_of_gt hn))
  have hzmin' : ∀ q ∈ K x, F z ≤ F q := Filter.eventually_principal.mp hzmin
  have hmin_le : F z ≤ F z' := hzmin' z' hz'K
  have hF_lt : F z' < F z := by
    dsimp [F]
    linarith [hUpperDiff, hLower, hu_lt, hakGz0]
  linarith


end Alzer
