import Solution.RadoPopoviciu.Helpers

open scoped BigOperators

namespace RadoPopoviciu

lemma rado_step (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) * (amPrefix x n - gmPrefix x n) ≤
      ((n + 1 : ℕ) : ℝ) * (amPrefix x (n + 1) - gmPrefix x (n + 1))) ∧
    ((n : ℝ) * (amPrefix x n - gmPrefix x n) =
      ((n + 1 : ℕ) : ℝ) * (amPrefix x (n + 1) - gmPrefix x (n + 1)) ↔
        x n = gmPrefix x n) := by
  classical
  have hn0 : 0 < n := hn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  let G0 : ℝ := gmPrefix x n
  let G1 : ℝ := gmPrefix x (n + 1)
  have hG0_pos : 0 < G0 := gmPrefix_pos x hx n
  have hG1_pos : 0 < G1 := gmPrefix_pos x hx (n + 1)
  let u : ℝ := G0 / G1
  let v : ℝ := x n / G1
  have hu : 0 < u := div_pos hG0_pos hG1_pos
  have hv : 0 < v := div_pos (hx n) hG1_pos
  have hP_pos : 0 < ∏ i ∈ Finset.range n, x i :=
    Finset.prod_pos fun i _ => hx i
  have hP_ne : (∏ i ∈ Finset.range n, x i) ≠ 0 := ne_of_gt hP_pos
  have hxne : x n ≠ 0 := ne_of_gt (hx n)
  have huv : u ^ n * v = 1 := by
    calc
      u ^ n * v = (G0 ^ n * x n) / (G1 ^ n * G1) := by
        dsimp [u, v]
        rw [div_pow, div_mul_div_comm]
      _ = (G0 ^ n * x n) / G1 ^ (n + 1) := by rw [← pow_succ]
      _ = (∏ i ∈ Finset.range n, x i) * x n /
            (∏ i ∈ Finset.range (n + 1), x i) := by
        rw [show G0 ^ n = ∏ i ∈ Finset.range n, x i from gmPrefix_pow x hx hn0,
          show G1 ^ (n + 1) = ∏ i ∈ Finset.range (n + 1), x i from
            gmPrefix_pow x hx (Nat.succ_pos n)]
      _ = (∏ i ∈ Finset.range n, x i) * x n /
            ((∏ i ∈ Finset.range n, x i) * x n) := by
        rw [Finset.prod_range_succ]
      _ = 1 := by rw [div_self (mul_ne_zero hP_ne hxne)]
  have hpair := log_pair_ineq hn0 hu hv huv
  have huG : u * G1 = G0 := by
    dsimp [u]
    exact div_mul_cancel₀ G0 (ne_of_gt hG1_pos)
  have hvG : v * G1 = x n := by
    dsimp [v]
    exact div_mul_cancel₀ (x n) (ne_of_gt hG1_pos)
  have hRHS_expand : ((n : ℝ) * u + v) * G1 = (n : ℝ) * G0 + x n := by
    calc
      ((n : ℝ) * u + v) * G1 = (n : ℝ) * (u * G1) + v * G1 := by ring
      _ = (n : ℝ) * G0 + x n := by rw [huG, hvG]
  have hmul := mul_le_mul_of_nonneg_right hpair.1 (le_of_lt hG1_pos)
  rw [hRHS_expand] at hmul
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
    simp only [Nat.cast_add, Nat.cast_one]
  have hG_bound : ((n + 1 : ℕ) : ℝ) * G1 ≤ (n : ℝ) * G0 + x n := by
    rw [hcast]
    exact hmul
  have hAstep := amPrefix_step x hn0
  have hAstep' : ((n : ℝ) + 1) * amPrefix x (n + 1) =
      (n : ℝ) * amPrefix x n + x n := by
    rw [← hcast]
    exact hAstep
  have hrado : (n : ℝ) * (amPrefix x n - gmPrefix x n)
      ≤ ((n + 1 : ℕ) : ℝ) * (amPrefix x (n + 1) - gmPrefix x (n + 1)) := by
    change (n : ℝ) * (amPrefix x n - G0)
      ≤ ((n + 1 : ℕ) : ℝ) * (amPrefix x (n + 1) - G1)
    simp_rw [mul_sub]
    rw [hAstep]
    nlinarith [hG_bound]
  have hmax_eq : ((n : ℝ) * (amPrefix x n - G0) =
      ((n + 1 : ℕ) : ℝ) * (amPrefix x (n + 1) - G1)) ↔
      ((n : ℝ) + 1) * G1 = (n : ℝ) * G0 + x n := by
    rw [hcast]
    simp_rw [mul_sub]
    rw [hAstep']
    constructor
    · intro h
      nlinarith [h]
    · intro h
      nlinarith [h]
  have hbound_eq : (((n : ℝ) + 1) * G1 = (n : ℝ) * G0 + x n) ↔
      ((n : ℝ) + 1 = (n : ℝ) * u + v) := by
    constructor
    · intro h
      apply mul_right_cancel₀ (ne_of_gt hG1_pos)
      rw [hRHS_expand]
      exact h
    · intro h
      rw [← hRHS_expand]
      exact congrArg (fun z : ℝ => z * G1) h
  have huv_iff : u = 1 ∧ v = 1 ↔ x n = G0 := by
    constructor
    · rintro ⟨hu1, hv1⟩
      have hG_eq : G0 = G1 := by
        dsimp [u] at hu1
        exact (div_eq_one_iff_eq (ne_of_gt hG1_pos)).mp hu1
      have hx_eq : x n = G1 := by
        dsimp [v] at hv1
        exact (div_eq_one_iff_eq (ne_of_gt hG1_pos)).mp hv1
      rw [hx_eq, ← hG_eq]
    · intro hx_eq
      have hpow_eq : G1 ^ (n + 1) = G0 ^ (n + 1) := by
        calc
          G1 ^ (n + 1) = ∏ i ∈ Finset.range (n + 1), x i :=
            gmPrefix_pow x hx (Nat.succ_pos n)
          _ = (∏ i ∈ Finset.range n, x i) * x n := by rw [Finset.prod_range_succ]
          _ = G0 ^ n * G0 := by
            rw [show G0 ^ n = ∏ i ∈ Finset.range n, x i from gmPrefix_pow x hx hn0,
              hx_eq]
          _ = G0 ^ (n + 1) := by rw [pow_succ]
      have hlog_eq : Real.log G1 = Real.log G0 := by
        have hlog := congrArg Real.log hpow_eq
        rw [Real.log_pow, Real.log_pow] at hlog
        exact mul_left_cancel₀
          (by exact_mod_cast Nat.succ_ne_zero n : ((n + 1 : ℕ) : ℝ) ≠ 0) hlog
      have hG_eq : G1 = G0 := Real.log_injOn_pos hG1_pos hG0_pos hlog_eq
      constructor
      · dsimp [u]
        rw [← hG_eq, div_self (ne_of_gt hG1_pos)]
      · dsimp [v]
        rw [hx_eq, ← hG_eq, div_self (ne_of_gt hG1_pos)]
  have h_eq : ((n : ℝ) * (amPrefix x n - G0) =
      ((n + 1 : ℕ) : ℝ) * (amPrefix x (n + 1) - G1)) ↔
      x n = G0 := hmax_eq.trans (hbound_eq.trans (hpair.2.trans huv_iff))
  have h_eq' : ((n : ℝ) * (amPrefix x n - gmPrefix x n) =
      ((n + 1 : ℕ) : ℝ) * (amPrefix x (n + 1) - gmPrefix x (n + 1)) ↔
        x n = gmPrefix x n) := by
    change ((n : ℝ) * (amPrefix x n - G0) =
      ((n + 1 : ℕ) : ℝ) * (amPrefix x (n + 1) - G1)) ↔ x n = G0
    exact h_eq
  exact ⟨hrado, h_eq'⟩

end RadoPopoviciu
