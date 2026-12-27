import Solution.RadoPopoviciu.Helpers

open scoped BigOperators

namespace RadoPopoviciu

lemma popoviciu_step (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) {n : ℕ} (hn : 1 ≤ n) :
    ((amPrefix x n / gmPrefix x n) ^ n ≤
      (amPrefix x (n + 1) / gmPrefix x (n + 1)) ^ (n + 1)) ∧
    ((amPrefix x n / gmPrefix x n) ^ n =
      (amPrefix x (n + 1) / gmPrefix x (n + 1)) ^ (n + 1) ↔
        x n = amPrefix x n) := by
  classical
  have hn0 : 0 < n := hn
  let A0 : ℝ := amPrefix x n
  let A1 : ℝ := amPrefix x (n + 1)
  have hA0_pos : 0 < A0 := amPrefix_pos x hx hn0
  have hA1_pos : 0 < A1 := amPrefix_pos x hx (Nat.succ_pos n)
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
    simp only [Nat.cast_add, Nat.cast_one]
  let a : ℝ := A0 / A1
  let b : ℝ := x n / A1
  have ha : 0 < a := div_pos hA0_pos hA1_pos
  have hb : 0 < b := div_pos (hx n) hA1_pos
  have hAstep : ((n + 1 : ℕ) : ℝ) * A1 = (n : ℝ) * A0 + x n := by
    dsimp [A0, A1]
    exact amPrefix_step x hn0
  have hlin : (n : ℝ) * a + b = (n : ℝ) + 1 := by
    dsimp [a, b]
    rw [← mul_div_assoc, ← add_div, ← hAstep, hcast]
    exact mul_div_cancel_right₀ ((n : ℝ) + 1) (ne_of_gt hA1_pos)
  have hpow := pow_mul_le_one_of_linear hn0 ha hb hlin
  have hA1pow_pos : 0 < A1 ^ (n + 1) := pow_pos hA1_pos _
  have hLHS : (a ^ n * b) * A1 ^ (n + 1) = A0 ^ n * x n := by
    dsimp [a, b]
    rw [div_pow, div_mul_div_comm, ← pow_succ,
      div_mul_cancel₀ (A0 ^ n * x n) (pow_ne_zero (n + 1) (ne_of_gt hA1_pos))]
  have hAM : A0 ^ n * x n ≤ A1 ^ (n + 1) := by
    have hmul := mul_le_mul_of_nonneg_right hpow.1 (le_of_lt hA1pow_pos)
    rw [hLHS, one_mul] at hmul
    exact hmul
  have hP0_pos : 0 < ∏ i ∈ Finset.range n, x i :=
    Finset.prod_pos fun i _ => hx i
  have hP0_ne : (∏ i ∈ Finset.range n, x i) ≠ 0 := ne_of_gt hP0_pos
  have hxne : x n ≠ 0 := ne_of_gt (hx n)
  have hG0pow : (gmPrefix x n) ^ n = ∏ i ∈ Finset.range n, x i :=
    gmPrefix_pow x hx hn0
  have hG1pow : (gmPrefix x (n + 1)) ^ (n + 1) =
      ∏ i ∈ Finset.range (n + 1), x i :=
    gmPrefix_pow x hx (Nat.succ_pos n)
  have hpop_le : (amPrefix x n / gmPrefix x n) ^ n ≤
      (amPrefix x (n + 1) / gmPrefix x (n + 1)) ^ (n + 1) := by
    change (A0 / gmPrefix x n) ^ n ≤ (A1 / gmPrefix x (n + 1)) ^ (n + 1)
    simp_rw [div_pow]
    rw [hG0pow, hG1pow, Finset.prod_range_succ]
    rw [div_le_iff₀ hP0_pos]
    have hRHS : A1 ^ (n + 1) / ((∏ i ∈ Finset.range n, x i) * x n)
        * (∏ i ∈ Finset.range n, x i) = A1 ^ (n + 1) / x n := by
      calc
        A1 ^ (n + 1) / ((∏ i ∈ Finset.range n, x i) * x n)
            * (∏ i ∈ Finset.range n, x i)
            = A1 ^ (n + 1) * (∏ i ∈ Finset.range n, x i) /
                ((∏ i ∈ Finset.range n, x i) * x n) := by rw [div_mul_eq_mul_div]
        _ = (∏ i ∈ Finset.range n, x i) * A1 ^ (n + 1) /
                ((∏ i ∈ Finset.range n, x i) * x n) := by
          rw [mul_comm (A1 ^ (n + 1)) (∏ i ∈ Finset.range n, x i)]
        _ = A1 ^ (n + 1) / x n := by
          rw [mul_div_mul_left _ _ hP0_ne]
    rw [hRHS]
    exact (le_div_iff₀ (hx n)).mpr hAM
  have hG0_pos : 0 < gmPrefix x n := gmPrefix_pos x hx n
  have hG1_pos : 0 < gmPrefix x (n + 1) := gmPrefix_pos x hx (n + 1)
  have hpop_eq_mul : (A0 / gmPrefix x n) ^ n =
      (A1 / gmPrefix x (n + 1)) ^ (n + 1) ↔ A0 ^ n * x n = A1 ^ (n + 1) := by
    simp_rw [div_pow]
    rw [hG0pow, hG1pow, Finset.prod_range_succ]
    rw [div_eq_div_iff hP0_ne (mul_ne_zero hP0_ne hxne)]
    constructor
    · intro h
      have h' : (A0 ^ n * x n) * (∏ i ∈ Finset.range n, x i)
          = A1 ^ (n + 1) * (∏ i ∈ Finset.range n, x i) := by
        calc
          (A0 ^ n * x n) * (∏ i ∈ Finset.range n, x i)
              = A0 ^ n * ((∏ i ∈ Finset.range n, x i) * x n) := by ring
          _ = A1 ^ (n + 1) * (∏ i ∈ Finset.range n, x i) := h
      exact mul_right_cancel₀ hP0_ne h'
    · intro h
      calc
        A0 ^ n * ((∏ i ∈ Finset.range n, x i) * x n)
            = (A0 ^ n * x n) * (∏ i ∈ Finset.range n, x i) := by ring
        _ = A1 ^ (n + 1) * (∏ i ∈ Finset.range n, x i) := by rw [h]
  have hmul_eq_iff : A0 ^ n * x n = A1 ^ (n + 1) ↔ a ^ n * b = 1 := by
    constructor
    · intro h
      apply mul_right_cancel₀ (ne_of_gt hA1pow_pos)
      rw [hLHS, h, one_mul]
    · intro h
      calc
        A0 ^ n * x n = (a ^ n * b) * A1 ^ (n + 1) := hLHS.symm
        _ = 1 * A1 ^ (n + 1) := by rw [h]
        _ = A1 ^ (n + 1) := by rw [one_mul]
  have hab_eq_iff : a = 1 ∧ b = 1 ↔ x n = A0 := by
    constructor
    · rintro ⟨ha1, hb1⟩
      have hA_eq : A0 = A1 := by
        dsimp [a] at ha1
        exact (div_eq_one_iff_eq (ne_of_gt hA1_pos)).mp ha1
      have hx_eq : x n = A1 := by
        dsimp [b] at hb1
        exact (div_eq_one_iff_eq (ne_of_gt hA1_pos)).mp hb1
      rw [hx_eq, ← hA_eq]
    · intro hx_eq
      have hA_eq : A1 = A0 := by
        have hpow_lin : ((n + 1 : ℕ) : ℝ) * A1 = ((n + 1 : ℕ) : ℝ) * A0 := by
          rw [hAstep, hx_eq, hcast, add_mul, one_mul]
        exact mul_left_cancel₀
          (by exact_mod_cast Nat.succ_ne_zero n : ((n + 1 : ℕ) : ℝ) ≠ 0) hpow_lin
      constructor
      · dsimp [a]
        rw [← hA_eq, div_self (ne_of_gt hA1_pos)]
      · dsimp [b]
        rw [hx_eq, ← hA_eq, div_self (ne_of_gt hA1_pos)]
  have hpop_eq : ((amPrefix x n / gmPrefix x n) ^ n =
      (amPrefix x (n + 1) / gmPrefix x (n + 1)) ^ (n + 1) ↔
        x n = amPrefix x n) := by
    change (A0 / gmPrefix x n) ^ n = (A1 / gmPrefix x (n + 1)) ^ (n + 1) ↔
      x n = A0
    exact hpop_eq_mul.trans (hmul_eq_iff.trans (hpow.2.trans hab_eq_iff))
  exact ⟨hpop_le, hpop_eq⟩

end RadoPopoviciu
