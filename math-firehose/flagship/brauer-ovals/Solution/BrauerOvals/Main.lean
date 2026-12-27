import Mathlib

open scoped BigOperators

/-- Deleted absolute row sum `R_i(A) = ∑_{j ≠ i} ‖A i j‖`. -/
noncomputable def delRowSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ‖A i j‖

namespace BrauerOvals

lemma row_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (v : Fin n → ℂ)
    (hv : A.mulVec v = μ • v) (r : Fin n) :
    (μ - A r r) * v r = ∑ k ∈ Finset.univ.erase r, A r k * v k := by
  have h := congr_fun hv r
  simp [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
    (fun k => A r k * v k) r (Finset.mem_univ r)
  calc
    (μ - A r r) * v r = μ * v r - A r r * v r := by ring
    _ = (∑ k ∈ Finset.univ, A r k * v k) - A r r * v r := by rw [← h]
    _ = ∑ k ∈ Finset.univ.erase r, A r k * v k := by
      rw [← hsplit]
      ring

theorem brauer_ovals_of_cassini_aux {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (hEig : ∃ v : Fin n → ℂ, v ≠ 0 ∧ A.mulVec v = μ • v) :
    ∃ i j : Fin n, i ≠ j ∧
      ‖μ - A i i‖ * ‖μ - A j j‖ ≤ delRowSum A i * delRowSum A j := by
  classical
  obtain ⟨v, hv_ne, hv_eig⟩ := hEig
  have hcard_univ : 0 < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i, -, hi_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun k => ‖v k‖) (Finset.card_pos.mp hcard_univ)
  have hv_exists : ∃ k : Fin n, v k ≠ 0 := by
    by_contra h
    apply hv_ne
    funext k
    by_contra hk
    exact h ⟨k, hk⟩
  obtain ⟨k0, hk0⟩ := hv_exists
  have hi_pos : 0 < ‖v i‖ := by
    have hk0_pos : 0 < ‖v k0‖ := norm_pos_iff.mpr hk0
    exact lt_of_lt_of_le hk0_pos (hi_max k0 (Finset.mem_univ k0))
  have hcard_erase : 0 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image (Finset.univ.erase i)
    (fun k => ‖v k‖) (Finset.card_pos.mp hcard_erase)
  have hji : j ≠ i := (Finset.mem_erase.mp hj_mem).1
  have hle_j : ∀ k : Fin n, k ≠ i → ‖v k‖ ≤ ‖v j‖ := by
    intro k hk
    exact hj_max k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
  have hj_le_i : ‖v j‖ ≤ ‖v i‖ := hi_max j (Finset.mem_univ j)
  have hrow := row_eq A μ v hv_eig
  refine ⟨i, j, Ne.symm hji, ?_⟩
  by_cases hvj0 : ‖v j‖ = 0
  · have hvk0 : ∀ k : Fin n, k ≠ i → v k = 0 := by
      intro k hk
      have hle := hle_j k hk
      have hnorm0 : ‖v k‖ = 0 := le_antisymm (by simpa [hvj0] using hle) (norm_nonneg _)
      exact norm_eq_zero.mp hnorm0
    have hsum_i : ∑ k ∈ Finset.univ.erase i, A i k * v k = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      simp [hvk0 k hki]
    have hmu : μ - A i i = 0 := by
      have h := hrow i
      rw [hsum_i] at h
      have hvi_ne : v i ≠ 0 := norm_pos_iff.mp hi_pos
      exact (mul_eq_zero.mp h).resolve_right hvi_ne
    have hRnonneg : 0 ≤ delRowSum A i * delRowSum A j := by
      apply mul_nonneg
      · exact Finset.sum_nonneg fun k _ => norm_nonneg (A i k)
      · exact Finset.sum_nonneg fun k _ => norm_nonneg (A j k)
    rw [hmu, norm_zero, zero_mul]
    exact hRnonneg
  · have hvj_pos : 0 < ‖v j‖ := lt_of_le_of_ne (norm_nonneg (v j)) (Ne.symm hvj0)
    have hbound_i : ‖μ - A i i‖ * ‖v i‖ ≤ delRowSum A i * ‖v j‖ := by
      have h4 : ∑ k ∈ Finset.univ.erase i, ‖A i k * v k‖
          ≤ ∑ k ∈ Finset.univ.erase i, ‖A i k‖ * ‖v j‖ := by
        apply Finset.sum_le_sum
        intro k hk
        rw [norm_mul]
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        exact mul_le_mul_of_nonneg_left (hle_j k hki) (norm_nonneg (A i k))
      have h5 : ∑ k ∈ Finset.univ.erase i, ‖A i k‖ * ‖v j‖
          = (∑ k ∈ Finset.univ.erase i, ‖A i k‖) * ‖v j‖ := by
        rw [← Finset.sum_mul]
      calc
        ‖μ - A i i‖ * ‖v i‖ = ‖(μ - A i i) * v i‖ := (norm_mul _ _).symm
        _ = ‖∑ k ∈ Finset.univ.erase i, A i k * v k‖ := by rw [hrow i]
        _ ≤ ∑ k ∈ Finset.univ.erase i, ‖A i k * v k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.univ.erase i, ‖A i k‖ * ‖v j‖ := h4
        _ = (∑ k ∈ Finset.univ.erase i, ‖A i k‖) * ‖v j‖ := h5
        _ = delRowSum A i * ‖v j‖ := rfl
    have hbound_j : ‖μ - A j j‖ * ‖v j‖ ≤ delRowSum A j * ‖v i‖ := by
      have h4 : ∑ k ∈ Finset.univ.erase j, ‖A j k * v k‖
          ≤ ∑ k ∈ Finset.univ.erase j, ‖A j k‖ * ‖v i‖ := by
        apply Finset.sum_le_sum
        intro k hk
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hi_max k (Finset.mem_univ k)) (norm_nonneg (A j k))
      have h5 : ∑ k ∈ Finset.univ.erase j, ‖A j k‖ * ‖v i‖
          = (∑ k ∈ Finset.univ.erase j, ‖A j k‖) * ‖v i‖ := by
        rw [← Finset.sum_mul]
      calc
        ‖μ - A j j‖ * ‖v j‖ = ‖(μ - A j j) * v j‖ := (norm_mul _ _).symm
        _ = ‖∑ k ∈ Finset.univ.erase j, A j k * v k‖ := by rw [hrow j]
        _ ≤ ∑ k ∈ Finset.univ.erase j, ‖A j k * v k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.univ.erase j, ‖A j k‖ * ‖v i‖ := h4
        _ = (∑ k ∈ Finset.univ.erase j, ‖A j k‖) * ‖v i‖ := h5
        _ = delRowSum A j * ‖v i‖ := rfl
    have hmul := mul_le_mul hbound_i hbound_j
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (Finset.sum_nonneg fun k _ => norm_nonneg (A i k)) (norm_nonneg _))
    have hleft : (‖μ - A i i‖ * ‖v i‖) * (‖μ - A j j‖ * ‖v j‖)
        = (‖μ - A i i‖ * ‖μ - A j j‖) * (‖v i‖ * ‖v j‖) := by ring
    have hright : (delRowSum A i * ‖v j‖) * (delRowSum A j * ‖v i‖)
        = (delRowSum A i * delRowSum A j) * (‖v i‖ * ‖v j‖) := by ring
    rw [hleft, hright] at hmul
    have hpos : 0 < ‖v i‖ * ‖v j‖ := mul_pos hi_pos hvj_pos
    exact le_of_mul_le_mul_right hmul hpos

end BrauerOvals
