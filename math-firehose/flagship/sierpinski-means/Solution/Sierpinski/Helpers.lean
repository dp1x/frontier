import Mathlib

open scoped BigOperators

/-- Prefix arithmetic mean of the first `k` entries of `x : ℕ → ℝ`. -/
noncomputable def spA (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.range k, x i) / (k : ℝ)

/-- Prefix geometric mean of the first `k` entries of `x : ℕ → ℝ`. -/
noncomputable def spG (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∏ i ∈ Finset.range k, x i) ^ ((k : ℝ)⁻¹)

/-- Prefix harmonic mean of the first `k` entries of `x : ℕ → ℝ`. -/
noncomputable def spH (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) / ∑ i ∈ Finset.range k, (x i)⁻¹

namespace Sierpinski

lemma spA_pos (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) {k : ℕ} (hk : 0 < k) :
    0 < spA x k := by
  unfold spA
  have hsum : 0 < ∑ i ∈ Finset.range k, x i :=
    Finset.sum_pos (fun i _ => hx i) ⟨0, Finset.mem_range.mpr hk⟩
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  exact div_pos hsum hkR

lemma spH_pos (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) {k : ℕ} (hk : 0 < k) :
    0 < spH x k := by
  unfold spH
  have hsum : 0 < ∑ i ∈ Finset.range k, (x i)⁻¹ :=
    Finset.sum_pos (fun i _ => inv_pos.mpr (hx i)) ⟨0, Finset.mem_range.mpr hk⟩
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  exact div_pos hkR hsum

lemma spG_pos (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) (k : ℕ) : 0 < spG x k := by
  unfold spG
  exact Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => hx i) _

lemma spG_pow (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) {k : ℕ} (hk : 0 < k) :
    spG x k ^ k = ∏ i ∈ Finset.range k, x i := by
  unfold spG
  simpa using (Real.rpow_inv_natCast_pow (x := ∏ i ∈ Finset.range k, x i)
    (le_of_lt (Finset.prod_pos fun i _ => hx i)) (Nat.ne_of_gt hk))

lemma sum_mul_inv_ge (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) {k : ℕ} (hk : 0 < k) :
    (k : ℝ) ^ 2 ≤
      (∑ i ∈ Finset.range k, x i) * (∑ i ∈ Finset.range k, (x i)⁻¹) := by
  have hSpos : 0 < ∑ i ∈ Finset.range k, x i :=
    Finset.sum_pos (fun i _ => hx i) ⟨0, Finset.mem_range.mpr hk⟩
  have htitu := Finset.sq_sum_div_le_sum_sq_div (s := Finset.range k)
    (f := fun _ : ℕ => (1 : ℝ)) (g := fun i : ℕ => x i) (fun i _ => hx i)
  have hle : (k : ℝ) ^ 2 / (∑ i ∈ Finset.range k, x i) ≤
      ∑ i ∈ Finset.range k, (x i)⁻¹ := by
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_div] using htitu
  have hmul := (div_le_iff₀ hSpos).mp hle
  nlinarith [hmul]

lemma spH_le_spA (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) {k : ℕ} (hk : 0 < k) :
    spH x k ≤ spA x k := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hIpos : 0 < ∑ i ∈ Finset.range k, (x i)⁻¹ :=
    Finset.sum_pos (fun i _ => inv_pos.mpr (hx i)) ⟨0, Finset.mem_range.mpr hk⟩
  have hCS := sum_mul_inv_ge x hx hk
  unfold spH spA
  rw [div_le_iff₀ hIpos, div_mul_eq_mul_div, le_div_iff₀ hkR]
  simpa [pow_two, mul_comm, mul_left_comm, mul_assoc] using hCS

lemma spH_eq_spA_iff (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) {k : ℕ} (hk : 0 < k) :
    spH x k = spA x k ↔ ∀ i < k, x i = x 0 := by
  classical
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let S : ℝ := ∑ i ∈ Finset.range k, x i
  let I : ℝ := ∑ i ∈ Finset.range k, (x i)⁻¹
  let A : ℝ := spA x k
  have hSpos : 0 < S := by
    dsimp [S]
    exact Finset.sum_pos (fun i _ => hx i) ⟨0, Finset.mem_range.mpr hk⟩
  have hIpos : 0 < I := by
    dsimp [I]
    exact Finset.sum_pos (fun i _ => inv_pos.mpr (hx i)) ⟨0, Finset.mem_range.mpr hk⟩
  have hApos : 0 < A := by
    dsimp [A]
    exact spA_pos x hx hk
  have hAId : A * (k : ℝ) = S := by
    dsimp [A, spA, S]
    exact div_mul_cancel₀ _ (ne_of_gt hkR)
  let T : ℝ := ∑ i ∈ Finset.range k, (x i - A) ^ 2 / x i
  have hterm_nonneg : ∀ i ∈ Finset.range k, 0 ≤ (x i - A) ^ 2 / x i := by
    intro i _
    exact div_nonneg (sq_nonneg _) (le_of_lt (hx i))
  have hterm_eq : ∀ i : ℕ, (x i - A) ^ 2 / x i = x i - 2 * A + A ^ 2 * (x i)⁻¹ := by
    intro i
    have hxi : x i ≠ 0 := ne_of_gt (hx i)
    field_simp [hxi]
    ring
  have hT_expr : T = A * (A * I - (k : ℝ)) := by
    have hsum_eq : T = S - (k : ℝ) * (2 * A) + A ^ 2 * I := by
      calc
        T = ∑ i ∈ Finset.range k, (x i - 2 * A + A ^ 2 * (x i)⁻¹) := by
          dsimp [T]
          exact Finset.sum_congr rfl fun i _ => hterm_eq i
        _ = (∑ i ∈ Finset.range k, x i) - (k : ℝ) * (2 * A) +
              A ^ 2 * (∑ i ∈ Finset.range k, (x i)⁻¹) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
        _ = S - (k : ℝ) * (2 * A) + A ^ 2 * I := rfl
    rw [hsum_eq, ← hAId]
    ring
  have hT_zero_iff : T = 0 ↔ ∀ i < k, x i = A := by
    constructor
    · intro hT0 i hi
      have hmem : i ∈ Finset.range k := Finset.mem_range.mpr hi
      have hterm0 : (x i - A) ^ 2 / x i = 0 := by
        have hsumzero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hT0
        exact hsumzero i hmem
      have hnum0 : (x i - A) ^ 2 = 0 := by
        have hxi : x i ≠ 0 := ne_of_gt (hx i)
        have hmul := congrArg (fun z => z * x i) hterm0
        have hl : ((x i - A) ^ 2 / x i) * x i = (x i - A) ^ 2 :=
          div_mul_cancel₀ _ hxi
        have hr : (0 : ℝ) * x i = 0 := zero_mul _
        rw [hl, hr] at hmul
        exact hmul
      have hzero : x i - A = 0 := by
        by_contra hne
        have hpos : 0 < (x i - A) ^ 2 := sq_pos_of_ne_zero hne
        linarith
      linarith
    · intro hconst
      dsimp [T]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hxi : x i = A := hconst i (Finset.mem_range.mp hi)
      simp [hxi]
  have hTAI_iff : spH x k = A ↔ A * I = (k : ℝ) := by
    unfold spH
    constructor
    · intro h
      have hmul := congrArg (fun z => z * I) h
      have hl : ((k : ℝ) / (∑ i ∈ Finset.range k, (x i)⁻¹)) * I = (k : ℝ) := by
        dsimp [I]
        exact div_mul_cancel₀ _ (ne_of_gt hIpos)
      rw [hl] at hmul
      exact hmul.symm
    · intro h
      have hk_eq : (k : ℝ) = A * I := h.symm
      calc
        (k : ℝ) / (∑ i ∈ Finset.range k, (x i)⁻¹) = (A * I) / I := by
          rw [hk_eq]
        _ = A := mul_div_cancel_right₀ A (ne_of_gt hIpos)
  have hA_eq_x0_of_const : (∀ i < k, x i = x 0) → A = x 0 := by
    intro hconst
    have hsum : (∑ i ∈ Finset.range k, x i) = (k : ℝ) * x 0 := by
      calc
        (∑ i ∈ Finset.range k, x i) = ∑ _i ∈ Finset.range k, x 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          exact hconst i (Finset.mem_range.mp hi)
        _ = (k : ℝ) * x 0 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp [A, spA]
    rw [hsum, mul_comm ((k : ℝ)) (x 0)]
    exact mul_div_cancel_right₀ (x 0) (ne_of_gt hkR)
  have hT_iff_AI : T = 0 ↔ A * I = (k : ℝ) := by
    rw [hT_expr]
    constructor
    · intro h
      rcases mul_eq_zero.mp h with hA0 | hdiff
      · linarith [hApos, hA0]
      · linarith
    · intro h
      have hdiff : A * I - (k : ℝ) = 0 := by linarith
      rw [hdiff, mul_zero]
  have hEq_iff_A : spH x k = spA x k ↔ ∀ i < k, x i = A := by
    have hspA : spA x k = A := rfl
    rw [hspA]
    exact hTAI_iff.trans (hT_iff_AI.symm.trans hT_zero_iff)
  constructor
  · intro h i hi
    have hAllA := hEq_iff_A.mp h
    have hA0 : A = x 0 := (hAllA 0 hk).symm
    have hxi : x i = A := hAllA i hi
    exact hxi.trans hA0
  · intro hconst
    have hA0 : A = x 0 := hA_eq_x0_of_const hconst
    have hAllA : ∀ i < k, x i = A := by
      intro i hi
      rw [hconst i hi, ← hA0]
    exact hEq_iff_A.mpr hAllA

lemma bernoulli_eq_imp {t : ℝ} {n : ℕ} (hn : 2 ≤ n) (ht : -1 < t)
    (heq : 1 + (n : ℝ) * t = (1 + t) ^ n) : t = 0 := by
  by_contra hne
  let P : ℕ → Prop := fun m => 1 + (m : ℝ) * t < (1 + t) ^ m
  have hbase : P 2 := by
    change 1 + (2 : ℝ) * t < (1 + t) ^ 2
    rw [show (1 + t) ^ 2 = 1 + 2 * t + t ^ 2 by ring]
    have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero hne
    linarith
  have hstep : ∀ m, 2 ≤ m → P m → P (m + 1) := by
    intro m hm ih
    have hmpos_nat : 0 < m := lt_of_lt_of_le (by norm_num) hm
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos_nat
    have h1t : 0 < 1 + t := by linarith
    have hmul := mul_lt_mul_of_pos_right ih h1t
    have hpos : 0 < (m : ℝ) * t ^ 2 := mul_pos hmpos (sq_pos_of_ne_zero hne)
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    dsimp [P] at ih ⊢
    rw [hcast, pow_succ]
    have hexpand : (1 + (m : ℝ) * t) * (1 + t) =
        1 + ((m : ℝ) + 1) * t + (m : ℝ) * t ^ 2 := by ring
    rw [hexpand] at hmul
    linarith [hmul, hpos]
  have hP_all : ∀ m, 2 ≤ m → P m := by
    intro m
    induction m with
    | zero => intro hm; omega
    | succ m ih =>
        intro hm
        by_cases hm1 : m = 1
        · subst hm1
          exact hbase
        · have hmge2 : 2 ≤ m := by omega
          exact hstep m hmge2 (ih hmge2)
  have hP : P n := hP_all n hn
  have hlt : 1 + (n : ℝ) * t < (1 + t) ^ n := hP
  linarith

end Sierpinski
