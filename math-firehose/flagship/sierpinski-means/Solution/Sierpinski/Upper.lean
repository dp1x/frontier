import Solution.Sierpinski.Const
import Solution.Sierpinski.Rado

open scoped BigOperators

namespace Sierpinski

lemma upper_bound_and_eq {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    let A := (∑ i : Fin n, x i) / (n : ℝ)
    let G := (∏ i : Fin n, x i) ^ ((n : ℝ)⁻¹)
    let H := (n : ℝ) / ∑ i : Fin n, (x i)⁻¹
    G ^ n ≤ A ^ (n - 1) * H ∧
    (3 ≤ n → (G ^ n = A ^ (n - 1) * H ↔ ∀ i j : Fin n, x i = x j)) := by
  classical
  let x' : ℕ → ℝ := fun i => if h : i < n then x ⟨i, h⟩ else 1
  have hx' : ∀ i, 0 < x' i := by
    intro i
    dsimp [x']
    split_ifs with h
    · exact hx ⟨i, h⟩
    · exact zero_lt_one
  have hsum_eq : (∑ i ∈ Finset.range n, x' i) = ∑ i : Fin n, x i := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [x']
    rw [dif_pos i.isLt]
  have hprod_eq : (∏ i ∈ Finset.range n, x' i) = ∏ i : Fin n, x i := by
    rw [Finset.prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp [x']
    rw [dif_pos i.isLt]
  have hinv_eq : (∑ i ∈ Finset.range n, (x' i)⁻¹) = ∑ i : Fin n, (x i)⁻¹ := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [x']
    rw [dif_pos i.isLt]
  let A : ℝ := (∑ i : Fin n, x i) / (n : ℝ)
  let G : ℝ := (∏ i : Fin n, x i) ^ ((n : ℝ)⁻¹)
  let H : ℝ := (n : ℝ) / ∑ i : Fin n, (x i)⁻¹
  have hAeq : spA x' n = A := by
    unfold spA
    rw [hsum_eq]
  have hGeq : spG x' n = G := by
    unfold spG
    rw [hprod_eq]
  have hHeq : spH x' n = H := by
    unfold spH
    rw [hinv_eq]
  have hApos : 0 < A := by
    dsimp [A]
    have hsumpos : 0 < ∑ i : Fin n, x i := by
      haveI : Nonempty (Fin n) := ⟨⟨0, lt_of_lt_of_le zero_lt_one hn⟩⟩
      exact Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
    have hnR : 0 < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hn
    exact div_pos hsumpos hnR
  have hGpos : 0 < G := by
    dsimp [G]
    exact Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => hx i) _
  have hHpos : 0 < H := by
    dsimp [H]
    have hsumpos : 0 < ∑ i : Fin n, (x i)⁻¹ := by
      haveI : Nonempty (Fin n) := ⟨⟨0, lt_of_lt_of_le zero_lt_one hn⟩⟩
      exact Finset.sum_pos (fun i _ => inv_pos.mpr (hx i)) Finset.univ_nonempty
    have hnR : 0 < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hn
    exact div_pos hnR hsumpos
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  let R : ℕ → ℝ := fun k => spA x' k ^ (k - 1) * spH x' k / spG x' k ^ k
  have hR_one : R 1 = 1 := R_one x' hx'
  have hR_two : R 2 = 1 := R_two x' hx'
  have hRn_eq : R n = A ^ (n - 1) * H / G ^ n := by
    dsimp [R]
    rw [hAeq, hHeq, hGeq]
  have hGpow_pos : 0 < G ^ n := pow_pos hGpos n
  have hmono_from_two : ∀ m, 2 ≤ m → R 2 ≤ R m := by
    intro m hm
    refine Nat.le_induction (m := 2) (P := fun k _ => R 2 ≤ R k) le_rfl ?_ m hm
    intro k hk ih
    have hk1 : 1 ≤ k := le_trans (by norm_num) hk
    have hstep := (rado_step x' hx' hk1).1
    exact le_trans ih hstep
  have hRn_ge_one : 1 ≤ R n := by
    by_cases hn1 : n = 1
    · rw [hn1, hR_one]
    · have hn2 : 2 ≤ n := by omega
      have h := hmono_from_two n hn2
      rwa [hR_two] at h
  have hUpper : G ^ n ≤ A ^ (n - 1) * H := by
    have h := hRn_ge_one
    rw [hRn_eq] at h
    exact (one_le_div hGpow_pos).mp h
  have hR_eq_one_iff : R n = 1 ↔ G ^ n = A ^ (n - 1) * H := by
    rw [hRn_eq]
    constructor
    · intro h
      have hmul := congrArg (fun z => z * G ^ n) h
      have hl : (A ^ (n - 1) * H / G ^ n) * G ^ n = A ^ (n - 1) * H :=
        div_mul_cancel₀ _ (ne_of_gt hGpow_pos)
      rw [hl, one_mul] at hmul
      exact hmul.symm
    · intro h
      rw [h]
      exact div_self (ne_of_gt hGpow_pos)
  have hrec : ∀ m, 3 ≤ m → R m = 1 → ∀ i < m, x' i = x' 0 := by
    intro m
    induction m with
    | zero => intro hm; omega
    | succ m ih =>
      intro hm hRm1
      by_cases hm2 : m = 2
      · subst hm2
        have hEq23 : R 2 = R 3 := by rw [hR_two, hRm1]
        have hcond := ((rado_step x' hx' (by norm_num : 1 ≤ 2)).2 (by norm_num)).mp hEq23
        have hA2 : spA x' 2 = x' 0 := spA_eq_const_of_all x' (by norm_num) (c := x' 0) hcond.1
        intro i hi
        interval_cases i
        · rfl
        · exact hcond.1 1 (by norm_num)
        · rw [hcond.2, hA2]
      · have hmge3 : 3 ≤ m := by omega
        have hRmLt : R m ≤ R (m + 1) := (rado_step x' hx' (by omega : 1 ≤ m)).1
        have hRm_eq : R m = 1 := by
          have hge := hmono_from_two m (by omega)
          rw [hR_two] at hge
          have hle : R m ≤ 1 := by rwa [hRm1] at hRmLt
          exact le_antisymm hle hge
        have hih := ih hmge3 hRm_eq
        have hEqStep : R m = R (m + 1) := by rw [hRm_eq, hRm1]
        have hcond := ((rado_step x' hx' (by omega : 1 ≤ m)).2 (by omega)).mp hEqStep
        have hAm : spA x' m = x' 0 := spA_eq_const_of_all x' (by omega) (c := x' 0) hih
        intro i hi
        by_cases him : i < m
        · exact hih i him
        · have him_eq : i = m := by omega
          subst him_eq
          rw [hcond.2, hAm]
  have hAll_eq_R1 : (∀ i j : Fin n, x i = x j) → R n = 1 := by
    intro hall
    have hc : 0 < x ⟨0, hn0⟩ := hx ⟨0, hn0⟩
    have hprefix : ∀ i < n, x' i = x ⟨0, hn0⟩ := by
      intro i hi
      dsimp [x']
      rw [dif_pos hi]
      exact hall ⟨i, hi⟩ ⟨0, hn0⟩
    have hAeq2 : spA x' n = x ⟨0, hn0⟩ :=
      spA_eq_const_of_all x' hn0 (c := x ⟨0, hn0⟩) hprefix
    have hHeq2 : spH x' n = x ⟨0, hn0⟩ :=
      spH_eq_const_of_all x' hn0 hc hprefix
    have hGeq2 : spG x' n = x ⟨0, hn0⟩ :=
      spG_eq_const_of_all x' hx' hn0 hc hprefix
    dsimp [R]
    rw [hAeq2, hHeq2, hGeq2]
    have hcne : x ⟨0, hn0⟩ ≠ 0 := ne_of_gt hc
    have hpow : x ⟨0, hn0⟩ ^ (n - 1) * x ⟨0, hn0⟩ = x ⟨0, hn0⟩ ^ n := by
      conv_lhs => rw [← pow_succ, Nat.sub_add_cancel hn]
    calc
      x ⟨0, hn0⟩ ^ (n - 1) * x ⟨0, hn0⟩ / x ⟨0, hn0⟩ ^ n
          = x ⟨0, hn0⟩ ^ n / x ⟨0, hn0⟩ ^ n := by rw [hpow]
      _ = 1 := div_self (pow_ne_zero n hcne)
  refine ⟨hUpper, ?_⟩
  intro hn3
  constructor
  · intro h
    have hR1 : R n = 1 := hR_eq_one_iff.mpr h
    have hAllPrefix := hrec n hn3 hR1
    intro i j
    have hxi : x' (i : ℕ) = x i := by
      dsimp [x']
      rw [dif_pos i.isLt]
    have hxj : x' (j : ℕ) = x j := by
      dsimp [x']
      rw [dif_pos j.isLt]
    have h0 : x' 0 = x ⟨0, hn0⟩ := by
      dsimp [x']
      rw [dif_pos hn0]
    have hleft : x' (i : ℕ) = x' 0 := hAllPrefix i i.isLt
    have hright : x' (j : ℕ) = x' 0 := hAllPrefix j j.isLt
    calc
      x i = x' (i : ℕ) := hxi.symm
      _ = x' 0 := hleft
      _ = x' (j : ℕ) := hright.symm
      _ = x j := hxj
  · intro hall
    exact hR_eq_one_iff.mp (hAll_eq_R1 hall)

end Sierpinski
