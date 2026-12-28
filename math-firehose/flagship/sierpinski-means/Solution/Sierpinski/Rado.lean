import Solution.Sierpinski.Step

open scoped BigOperators

namespace Sierpinski

lemma rado_step (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) {n : ℕ} (hn : 1 ≤ n) :
    let R : ℕ → ℝ := fun k => spA x k ^ (k - 1) * spH x k / spG x k ^ k
    R n ≤ R (n + 1) ∧
    (2 ≤ n → (R n = R (n + 1) ↔ (∀ i < n, x i = x 0) ∧ x n = spA x n)) := by
  classical
  let R : ℕ → ℝ := fun k => spA x k ^ (k - 1) * spH x k / spG x k ^ k
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  let A : ℝ := spA x n
  let H : ℝ := spH x n
  let G : ℝ := spG x n
  have hApos : 0 < A := spA_pos x hx hn0
  have hHpos : 0 < H := spH_pos x hx hn0
  have hGpos : 0 < G := spG_pos x hx n
  let a : ℝ := x n / A
  let b : ℝ := H / x n
  have ha_pos : 0 < a := div_pos (hx n) hApos
  have hb_pos : 0 < b := div_pos hHpos (hx n)
  have hab_eq : a * b = H / A := by
    dsimp [a, b]
    field_simp [ne_of_gt hApos, ne_of_gt (hx n)]
  have hab_le : a * b ≤ 1 := by
    rw [hab_eq, div_le_one hApos]
    exact spH_le_spA x hx hn0
  let c : ℝ := ((n : ℝ) + a) / ((n : ℝ) + 1)
  let d : ℝ := ((n : ℝ) + 1) / ((n : ℝ) + b)
  let U : ℝ := a * ((n : ℝ) + b) / ((n : ℝ) + 1)
  have hxn_eq : x n = a * A := by
    dsimp [a]
    exact (div_mul_cancel₀ (x n) (ne_of_gt hApos)).symm
  have hA_succ : spA x (n + 1) = A * c := by
    rw [spA_succ x hn0]
    have hspA_ne : spA x n ≠ 0 := ne_of_gt (spA_pos x hx hn0)
    have h1pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp [A, c, a]
    field_simp [hspA_ne, ne_of_gt (hx n), ne_of_gt h1pos]
    ring
  have hH_succ : spH x (n + 1) = H * d := by
    rw [spH_succ x hx hn0]
    have hspH_ne : spH x n ≠ 0 := ne_of_gt (spH_pos x hx hn0)
    have h1pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp [H, d, b]
    field_simp [hspH_ne, ne_of_gt (hx n), ne_of_gt h1pos]
    ring
  have hG_succ : spG x (n + 1) ^ (n + 1) = G ^ n * (a * A) := by
    rw [spG_succ_pow x hx hn]
    dsimp [G]
    rw [hxn_eq]
  have hpowA : A ^ n = A ^ (n - 1) * A := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    rw [pow_succ]
  have hUp_pos : 0 < U := by
    dsimp [U]
    exact div_pos (mul_pos ha_pos (by linarith [hb_pos, hnR])) (by linarith [hnR])
  have hR_succ : R (n + 1) = (A ^ (n - 1) * H / G ^ n) * (c ^ n / U) := by
    have hR1 : R (n + 1) =
        (spA x (n + 1)) ^ n * spH x (n + 1) / (spG x (n + 1)) ^ (n + 1) := by
      dsimp [R]
    rw [hR1, hA_succ, hH_succ, hG_succ, mul_pow, hpowA]
    dsimp [c, d, U]
    field_simp [ne_of_gt hApos, ne_of_gt hHpos, pow_ne_zero (n - 1) (ne_of_gt hApos),
      pow_ne_zero n (ne_of_gt hGpos), ne_of_gt ha_pos, ne_of_gt (hx n),
      ne_of_gt (by positivity : (0 : ℝ) < (n : ℝ) + 1), ne_of_gt hnR, ne_of_gt hb_pos]
  have hRpos : 0 < R n := by
    have hRn : R n = A ^ (n - 1) * H / G ^ n := by rfl
    rw [hRn]
    exact div_pos (mul_pos (pow_pos hApos (n - 1)) hHpos) (pow_pos hGpos n)
  have hkey := key_ineq hn ha_pos hb_pos hab_le
  have hratio_ge : 1 ≤ c ^ n / U := by
    apply (one_le_div hUp_pos).mpr
    exact hkey
  have hRn_le : R n ≤ R (n + 1) := by
    calc
      R n = R n * 1 := (mul_one _).symm
      _ ≤ R n * (c ^ n / U) := mul_le_mul_of_nonneg_left hratio_ge (le_of_lt hRpos)
      _ = R (n + 1) := by rw [hR_succ]
  refine ⟨hRn_le, ?_⟩
  intro hn2
  constructor
  · intro hEq
    have hfac_mul : R n * (c ^ n / U) = R n * 1 := by
      calc
        R n * (c ^ n / U) = R (n + 1) := hR_succ.symm
        _ = R n := hEq.symm
        _ = R n * 1 := (mul_one _).symm
    have hfac : c ^ n / U = 1 :=
      (mul_left_cancel₀ (ne_of_gt hRpos)) hfac_mul
    have hVeqU : c ^ n = U := by
      have hmul := congrArg (fun z => z * U) hfac
      have hl : (c ^ n / U) * U = c ^ n := div_mul_cancel₀ _ (ne_of_gt hUp_pos)
      rw [hl, one_mul] at hmul
      exact hmul
    have hkey_eq : a * ((n : ℝ) + b) / ((n : ℝ) + 1) =
        (((n : ℝ) + a) / ((n : ℝ) + 1)) ^ n := by
      dsimp [U, c] at hVeqU ⊢
      exact hVeqU.symm
    rcases (key_ineq_eq_iff hn2 ha_pos hb_pos hab_le).mp hkey_eq with ⟨hab1, ha1⟩
    have hHA : H = A := by
      have h1 : H / A = 1 := by rw [← hab_eq, hab1]
      have hmul := congrArg (fun z => z * A) h1
      have hl : (H / A) * A = H := div_mul_cancel₀ H (ne_of_gt hApos)
      rw [hl, one_mul] at hmul
      exact hmul
    have hleft : ∀ i < n, x i = x 0 := by
      have hspH_eq : spH x n = spA x n := by
        dsimp [H, A] at hHA
        exact hHA
      exact (spH_eq_spA_iff x hx hn0).mp hspH_eq
    have hxn_A : x n = A := by
      have hmul := congrArg (fun z => z * A) ha1
      have hl : (x n / A) * A = x n := div_mul_cancel₀ (x n) (ne_of_gt hApos)
      rw [hl, one_mul] at hmul
      exact hmul
    exact ⟨hleft, by dsimp [A] at hxn_A; exact hxn_A⟩
  · rintro ⟨hleft, hxnA⟩
    have hHA : H = A := by
      have hspH_eq : spH x n = spA x n :=
        (spH_eq_spA_iff x hx hn0).mpr hleft
      dsimp [H, A]
      exact hspH_eq
    have hab1 : a * b = 1 := by
      rw [hab_eq, hHA]
      exact div_self (ne_of_gt hApos)
    have hxn_A : x n = A := by
      dsimp [A]
      exact hxnA
    have ha1 : a = 1 := by
      dsimp [a]
      rw [hxn_A]
      exact div_self (ne_of_gt hApos)
    have hkey_eq : a * ((n : ℝ) + b) / ((n : ℝ) + 1) =
        (((n : ℝ) + a) / ((n : ℝ) + 1)) ^ n :=
      (key_ineq_eq_iff hn2 ha_pos hb_pos hab_le).mpr ⟨hab1, ha1⟩
    have hVeqU : c ^ n = U := by
      dsimp [U, c]
      exact hkey_eq.symm
    have hfac : c ^ n / U = 1 := by
      rw [hVeqU]
      exact div_self (ne_of_gt hUp_pos)
    calc
      R n = R n * 1 := (mul_one _).symm
      _ = R n * (c ^ n / U) := by rw [hfac]
      _ = R (n + 1) := by rw [hR_succ]

end Sierpinski
