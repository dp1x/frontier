import Solution.Sierpinski.Upper

open scoped BigOperators

namespace Sierpinski

lemma sierpinski_aux :
    (∀ (x : ℕ → ℝ), (∀ i, 0 < x i) → ∀ n : ℕ, 1 ≤ n →
      let R : ℕ → ℝ := fun k => spA x k ^ (k - 1) * spH x k / spG x k ^ k
      (R n ≤ R (n + 1)) ∧
      (2 ≤ n → (R n = R (n + 1) ↔ (∀ i < n, x i = x 0) ∧ x n = spA x n))) ∧
    (∀ {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i),
      let A := (∑ i : Fin n, x i) / (n : ℝ)
      let G := (∏ i : Fin n, x i) ^ ((n : ℝ)⁻¹)
      let H := (n : ℝ) / ∑ i : Fin n, (x i)⁻¹
      G ^ n ≤ A ^ (n - 1) * H ∧
      A * H ^ (n - 1) ≤ G ^ n ∧
      (3 ≤ n → (G ^ n = A ^ (n - 1) * H ↔ ∀ i j : Fin n, x i = x j)) ∧
      (3 ≤ n → (A * H ^ (n - 1) = G ^ n ↔ ∀ i j : Fin n, x i = x j))) := by
  constructor
  · intro x hx n hn
    exact rado_step x hx hn
  · intro n hn x hx
    have hup0 := upper_bound_and_eq hn x hx
    let A : ℝ := (∑ i : Fin n, x i) / (n : ℝ)
    let G : ℝ := (∏ i : Fin n, x i) ^ ((n : ℝ)⁻¹)
    let H : ℝ := (n : ℝ) / ∑ i : Fin n, (x i)⁻¹
    have hup1 : G ^ n ≤ A ^ (n - 1) * H := by
      simpa only [A, G, H] using hup0.1
    have hup2 : (3 ≤ n) → (G ^ n = A ^ (n - 1) * H ↔ ∀ i j : Fin n, x i = x j) := by
      intro hn3
      simpa only [A, G, H] using hup0.2 hn3
    let y : Fin n → ℝ := fun i => (x i)⁻¹
    have hy : ∀ i, 0 < y i := fun i => inv_pos.mpr (hx i)
    have hupy0 := upper_bound_and_eq hn y hy
    let Ay : ℝ := (∑ i : Fin n, y i) / (n : ℝ)
    let Gy : ℝ := (∏ i : Fin n, y i) ^ ((n : ℝ)⁻¹)
    let Hy : ℝ := (n : ℝ) / ∑ i : Fin n, (y i)⁻¹
    have hupy1 : Gy ^ n ≤ Ay ^ (n - 1) * Hy := by
      simpa only [Ay, Gy, Hy] using hupy0.1
    have hupy2 : (3 ≤ n) → (Gy ^ n = Ay ^ (n - 1) * Hy ↔ ∀ i j : Fin n, y i = y j) := by
      intro hn3
      simpa only [Ay, Gy, Hy] using hupy0.2 hn3
    have hApos : 0 < A := by
      dsimp [A]
      haveI : Nonempty (Fin n) := ⟨⟨0, lt_of_lt_of_le zero_lt_one hn⟩⟩
      have hsumpos : 0 < ∑ i : Fin n, x i :=
        Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
      exact div_pos hsumpos (by exact_mod_cast lt_of_lt_of_le zero_lt_one hn)
    have hGpos : 0 < G := by
      dsimp [G]
      exact Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => hx i) _
    have hHpos : 0 < H := by
      dsimp [H]
      haveI : Nonempty (Fin n) := ⟨⟨0, lt_of_lt_of_le zero_lt_one hn⟩⟩
      have hsumpos : 0 < ∑ i : Fin n, (x i)⁻¹ :=
        Finset.sum_pos (fun i _ => inv_pos.mpr (hx i)) Finset.univ_nonempty
      exact div_pos (by exact_mod_cast lt_of_lt_of_le zero_lt_one hn) hsumpos
    have hA_y : Ay = H⁻¹ := by
      dsimp [Ay, y, H]
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one hn)
      have hIpos : 0 < ∑ i : Fin n, (x i)⁻¹ := by
        haveI : Nonempty (Fin n) := ⟨⟨0, lt_of_lt_of_le zero_lt_one hn⟩⟩
        exact Finset.sum_pos (fun i _ => inv_pos.mpr (hx i)) Finset.univ_nonempty
      field_simp [hnR, ne_of_gt hIpos]
    have hG_y : Gy = G⁻¹ := by
      dsimp [Gy, y, G]
      have hPpos : 0 < ∏ i : Fin n, x i := Finset.prod_pos fun i _ => hx i
      rw [Finset.prod_inv_distrib]
      exact Real.inv_rpow (le_of_lt hPpos) _
    have hH_y : Hy = A⁻¹ := by
      dsimp [Hy, y, A]
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one hn)
      have hsumpos : 0 < ∑ i : Fin n, x i := by
        haveI : Nonempty (Fin n) := ⟨⟨0, lt_of_lt_of_le zero_lt_one hn⟩⟩
        exact Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
      simp only [inv_inv]
      rw [inv_div]
      field_simp [hnR, ne_of_gt hsumpos]
    have hLower_raw : Gy ^ n ≤ Ay ^ (n - 1) * Hy := hupy1
    rw [hA_y, hG_y, hH_y] at hLower_raw
    have hLower : A * H ^ (n - 1) ≤ G ^ n := by
      have h1 : (G ^ n)⁻¹ ≤ (A * H ^ (n - 1))⁻¹ := by
        calc
          (G ^ n)⁻¹ = (G⁻¹) ^ n := (inv_pow G n).symm
          _ ≤ (H⁻¹) ^ (n - 1) * A⁻¹ := hLower_raw
          _ = (A * H ^ (n - 1))⁻¹ := by
            rw [inv_pow, mul_inv]
            ring
      have hAHpos : 0 < A * H ^ (n - 1) := mul_pos hApos (pow_pos hHpos (n - 1))
      exact (inv_le_inv₀ (pow_pos hGpos n) hAHpos).mp h1
    have hLower_eq_iff : (3 ≤ n) →
        (A * H ^ (n - 1) = G ^ n ↔ ∀ i j : Fin n, x i = x j) := by
      intro hn3
      have hy_eq_iff : (∀ i j : Fin n, y i = y j) ↔ ∀ i j : Fin n, x i = x j := by
        constructor
        · intro h i j
          exact inv_injective (h i j)
        · intro h i j
          dsimp [y]
          rw [h i j]
      have hEq_y := hupy2 hn3
      have hLeft_iff : (Gy ^ n = Ay ^ (n - 1) * Hy) ↔ (A * H ^ (n - 1) = G ^ n) := by
        rw [hA_y, hG_y, hH_y]
        rw [inv_pow, inv_pow]
        have hprod_eq : (H ^ (n - 1))⁻¹ * A⁻¹ = (A * H ^ (n - 1))⁻¹ := by
          rw [mul_inv]
          ring
        rw [hprod_eq]
        constructor
        · intro h
          exact inv_injective h
        · intro h
          rw [h]
      rw [← hLeft_iff, hEq_y, hy_eq_iff]
    exact ⟨hup1, hLower, hup2, hLower_eq_iff⟩

end Sierpinski
