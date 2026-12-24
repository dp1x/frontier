import Solution.Sinkhorn.Basic

namespace Sinkhorn

/-- Entry formula for a two-sided diagonal scaling. -/
lemma scaled_apply {n : ℕ} (r s : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (Matrix.diagonal r * A * Matrix.diagonal s) i j = r i * A i j * s j := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Uniqueness of the Sinkhorn scaling: any two positive scalings of a strictly positive
matrix to a doubly stochastic matrix differ by `(c • r, c⁻¹ • s)`. -/
lemma uniqueness {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 < A i j)
    (r s r' s' : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hs : ∀ j, 0 < s j)
    (hr' : ∀ i, 0 < r' i) (hs' : ∀ j, 0 < s' j)
    (hB : Matrix.diagonal r * A * Matrix.diagonal s ∈ doublyStochastic ℝ (Fin n))
    (hB' : Matrix.diagonal r' * A * Matrix.diagonal s' ∈ doublyStochastic ℝ (Fin n)) :
    ∃ c : ℝ, 0 < c ∧ (∀ i, r' i = c * r i) ∧ (∀ j, s' j = c⁻¹ * s j) := by
  classical
  have hBpos : ∀ i j, 0 < r i * A i j * s j :=
    fun i j => mul_pos (mul_pos (hr i) (hA i j)) (hs j)
  have hrowB : ∀ i, ∑ j, r i * A i j * s j = 1 := by
    intro i
    have h := (mem_doublyStochastic_iff_sum.mp hB).2.1 i
    simpa only [scaled_apply] using h
  have hcolB : ∀ j, ∑ i, r i * A i j * s j = 1 := by
    intro j
    have h := (mem_doublyStochastic_iff_sum.mp hB).2.2 j
    simpa only [scaled_apply] using h
  have hrowB' : ∀ i, ∑ j, r' i * A i j * s' j = 1 := by
    intro i
    have h := (mem_doublyStochastic_iff_sum.mp hB').2.1 i
    simpa only [scaled_apply] using h
  have hcolB' : ∀ j, ∑ i, r' i * A i j * s' j = 1 := by
    intro j
    have h := (mem_doublyStochastic_iff_sum.mp hB').2.2 j
    simpa only [scaled_apply] using h
  set p : Fin n → ℝ := fun i => r' i / r i with hp_def
  set q : Fin n → ℝ := fun j => s' j / s j with hq_def
  have hp_apply : ∀ i, p i = r' i / r i := fun _ => rfl
  have hq_apply : ∀ j, q j = s' j / s j := fun _ => rfl
  have hp_pos : ∀ i, 0 < p i := by
    intro i
    rw [hp_apply]
    exact div_pos (hr' i) (hr i)
  have hq_pos : ∀ j, 0 < q j := by
    intro j
    rw [hq_apply]
    exact div_pos (hs' j) (hs j)
  have hfact : ∀ i j, r' i * A i j * s' j = p i * (r i * A i j * s j) * q j := by
    intro i j
    rw [hp_apply, hq_apply]
    have h1 : r i ≠ 0 := ne_of_gt (hr i)
    have h2 : s j ≠ 0 := ne_of_gt (hs j)
    field_simp
  have hrowP : ∀ i, ∑ j, p i * (r i * A i j * s j) * q j = 1 := by
    intro i
    rw [← hrowB' i]
    exact Finset.sum_congr rfl fun j _ => (hfact i j).symm
  have hcolP : ∀ j, ∑ i, p i * (r i * A i j * s j) * q j = 1 := by
    intro j
    rw [← hcolB' j]
    exact Finset.sum_congr rfl fun i _ => (hfact i j).symm
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i_max, -, hi_max⟩ :=
    Finset.exists_max_image Finset.univ p hne
  obtain ⟨j_min, -, hj_min⟩ :=
    Finset.exists_min_image Finset.univ q hne
  have hple : ∀ i, p i ≤ p i_max := fun i => hi_max i (Finset.mem_univ i)
  have hqge : ∀ j, q j_min ≤ q j := fun j => hj_min j (Finset.mem_univ j)
  have hPQ : p i_max * q j_min = 1 := by
    apply le_antisymm
    · calc p i_max * q j_min
          = ∑ j, p i_max * (r i_max * A i_max j * s j) * q j_min := by
            rw [Finset.sum_congr rfl (g := fun j =>
              (p i_max * q j_min) * (r i_max * A i_max j * s j)) (fun j _ => by ring),
              ← Finset.mul_sum, hrowB i_max, mul_one]
        _ ≤ ∑ j, p i_max * (r i_max * A i_max j * s j) * q j :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hqge j)
                (mul_nonneg (hp_pos i_max).le (hBpos i_max j).le)
        _ = 1 := hrowP i_max
    · calc (1 : ℝ) = ∑ i, p i * (r i * A i j_min * s j_min) * q j_min :=
            (hcolP j_min).symm
        _ ≤ ∑ i, p i_max * (r i * A i j_min * s j_min) * q j_min :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hple i) (hBpos i j_min).le)
                (hq_pos j_min).le
        _ = p i_max * q j_min := by
            rw [Finset.sum_congr rfl (g := fun i =>
              (p i_max * q j_min) * (r i * A i j_min * s j_min)) (fun i _ => by ring),
              ← Finset.mul_sum, hcolB j_min, mul_one]
  have hsum_min_row : ∑ j, p i_max * (r i_max * A i_max j * s j) * q j_min = 1 := by
    rw [Finset.sum_congr rfl (g := fun j =>
      (p i_max * q j_min) * (r i_max * A i_max j * s j)) (fun j _ => by ring),
      ← Finset.mul_sum, hrowB i_max, mul_one, hPQ]
  have hsum_min_col : ∑ i, p i_max * (r i * A i j_min * s j_min) * q j_min = 1 := by
    rw [Finset.sum_congr rfl (g := fun i =>
      (p i_max * q j_min) * (r i * A i j_min * s j_min)) (fun i _ => by ring),
      ← Finset.mul_sum, hcolB j_min, mul_one, hPQ]
  have hq_eq : ∀ j, q j = q j_min := by
    intro j
    have hnonneg : ∀ j' ∈ Finset.univ,
        0 ≤ p i_max * (r i_max * A i_max j' * s j') * q j'
          - p i_max * (r i_max * A i_max j' * s j') * q j_min := by
      intro j' _
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hqge j')
        (mul_nonneg (hp_pos i_max).le (hBpos i_max j').le))
    have hsum0 : ∑ j', (p i_max * (r i_max * A i_max j' * s j') * q j'
        - p i_max * (r i_max * A i_max j' * s j') * q j_min) = 0 := by
      rw [Finset.sum_sub_distrib, hrowP i_max, hsum_min_row, sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 j (Finset.mem_univ j)
    have heq : p i_max * (r i_max * A i_max j * s j) * q j
        = p i_max * (r i_max * A i_max j * s j) * q j_min := sub_eq_zero.mp hterm
    exact mul_left_cancel₀
      (ne_of_gt (mul_pos (hp_pos i_max) (hBpos i_max j))) heq
  have hp_eq : ∀ i, p i = p i_max := by
    intro i
    have hnonneg : ∀ i' ∈ Finset.univ,
        0 ≤ p i_max * (r i' * A i' j_min * s j_min) * q j_min
          - p i' * (r i' * A i' j_min * s j_min) * q j_min := by
      intro i' _
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hple i') (hBpos i' j_min).le) (hq_pos j_min).le)
    have hsum0 : ∑ i', (p i_max * (r i' * A i' j_min * s j_min) * q j_min
        - p i' * (r i' * A i' j_min * s j_min) * q j_min) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_min_col, hcolP j_min, sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 i (Finset.mem_univ i)
    have heq : p i_max * (r i * A i j_min * s j_min) * q j_min
        = p i * (r i * A i j_min * s j_min) * q j_min := sub_eq_zero.mp hterm
    have hcancel : p i_max * (r i * A i j_min * s j_min)
        = p i * (r i * A i j_min * s j_min) :=
      mul_right_cancel₀ (ne_of_gt (hq_pos j_min)) heq
    exact (mul_right_cancel₀ (ne_of_gt (hBpos i j_min)) hcancel).symm
  refine ⟨p i_max, hp_pos i_max, ?_, ?_⟩
  · intro i
    have hpi := hp_eq i
    rw [hp_apply i, hp_apply i_max] at hpi
    rw [hp_apply i_max]
    calc r' i = (r' i / r i) * r i := (div_mul_cancel₀ _ (ne_of_gt (hr i))).symm
      _ = (r' i_max / r i_max) * r i := by rw [hpi]
  · intro j
    have hqj := hq_eq j
    have hqmin : q j_min = (p i_max)⁻¹ := by
      rw [mul_comm] at hPQ
      exact eq_inv_of_mul_eq_one_left hPQ
    calc s' j = q j * s j := by
          rw [hq_apply]
          exact (div_mul_cancel₀ _ (ne_of_gt (hs j))).symm
      _ = q j_min * s j := by rw [hqj]
      _ = (p i_max)⁻¹ * s j := by rw [hqmin]

end Sinkhorn
