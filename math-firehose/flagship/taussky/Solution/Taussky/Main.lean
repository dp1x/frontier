import Mathlib

open scoped BigOperators

/-- A square matrix `A` is *irreducible* (strongly connected off-diagonal support graph). -/
def MatrixIrreducible {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j : Fin n, Relation.ReflTransGen (fun a b : Fin n => a ≠ b ∧ A a b ≠ 0) i j

namespace Taussky

theorem taussky_invertible_aux {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ)
    (hIrr : MatrixIrreducible A)
    (hWeak : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ≤ ‖A i i‖)
    (hStrict : ∃ i₀ : Fin n, ∑ j ∈ Finset.univ.erase i₀, ‖A i₀ j‖ < ‖A i₀ i₀‖) :
    IsUnit A.det := by
  classical
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hcard_univ : 0 < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hn
  obtain ⟨i_max, -, hi_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun k => ‖v k‖) (Finset.card_pos.mp hcard_univ)
  let M : ℝ := ‖v i_max‖
  have hM_eq : ‖v i_max‖ = M := rfl
  have hmax_le : ∀ k : Fin n, ‖v k‖ ≤ M := fun k => hi_max k (Finset.mem_univ k)
  have hv_exists : ∃ k : Fin n, v k ≠ 0 := by
    by_contra h
    apply hv_ne
    funext k
    by_contra hk
    exact h ⟨k, hk⟩
  have hMpos : 0 < M := by
    obtain ⟨k0, hk0⟩ := hv_exists
    exact lt_of_lt_of_le (norm_pos_iff.mpr hk0) (hmax_le k0)
  have hrow_eq : ∀ a : Fin n,
      A a a * v a = - ∑ k ∈ Finset.univ.erase a, A a k * v k := by
    intro a
    have h := congr_fun hv_zero a
    simp [Matrix.mulVec, dotProduct] at h
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun k => A a k * v k) (Finset.mem_univ a)
    have hzero : A a a * v a + ∑ k ∈ Finset.univ.erase a, A a k * v k = 0 := by
      rw [hsplit, h]
    calc
      A a a * v a = (A a a * v a + ∑ k ∈ Finset.univ.erase a, A a k * v k)
          - ∑ k ∈ Finset.univ.erase a, A a k * v k := by ring
      _ = - ∑ k ∈ Finset.univ.erase a, A a k * v k := by rw [hzero]; ring
  have hbound : ∀ a : Fin n, ‖v a‖ = M →
      ‖A a a‖ * M ≤ (∑ k ∈ Finset.univ.erase a, ‖A a k‖) * M := by
    intro a hva
    have h5 : ∑ k ∈ Finset.univ.erase a, ‖A a k * v k‖
        ≤ ∑ k ∈ Finset.univ.erase a, ‖A a k‖ * M := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hmax_le k) (norm_nonneg (A a k))
    have h6 : ∑ k ∈ Finset.univ.erase a, ‖A a k‖ * M
        = (∑ k ∈ Finset.univ.erase a, ‖A a k‖) * M := by
      rw [← Finset.sum_mul]
    calc
      ‖A a a‖ * M = ‖A a a‖ * ‖v a‖ := by rw [hva]
      _ = ‖A a a * v a‖ := (norm_mul _ _).symm
      _ = ‖∑ k ∈ Finset.univ.erase a, A a k * v k‖ := by rw [hrow_eq a, norm_neg]
      _ ≤ ∑ k ∈ Finset.univ.erase a, ‖A a k * v k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.univ.erase a, ‖A a k‖ * M := h5
      _ = (∑ k ∈ Finset.univ.erase a, ‖A a k‖) * M := h6
  have hprop : ∀ a b : Fin n, a ≠ b → A a b ≠ 0 → ‖v a‖ = M → ‖v b‖ = M := by
    intro a b hab hAb hva
    have hle1 := hbound a hva
    have hle2 : ∑ k ∈ Finset.univ.erase a, ‖A a k‖ * M ≤ ‖A a a‖ * M := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hWeak a) (le_of_lt hMpos)
    have hS1_le_S2 :
        ∑ k ∈ Finset.univ.erase a, ‖A a k‖ * ‖v k‖
        ≤ ∑ k ∈ Finset.univ.erase a, ‖A a k‖ * M := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left (hmax_le k) (norm_nonneg (A a k))
    have hS0_le_S1 :
        ‖A a a‖ * M ≤ ∑ k ∈ Finset.univ.erase a, ‖A a k‖ * ‖v k‖ := by
      have h1 : ‖A a a‖ * M = ‖A a a * v a‖ := by
        rw [← hva, norm_mul]
      rw [h1, hrow_eq a, norm_neg]
      calc
        ‖∑ k ∈ Finset.univ.erase a, A a k * v k‖
            ≤ ∑ k ∈ Finset.univ.erase a, ‖A a k * v k‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.univ.erase a, ‖A a k‖ * ‖v k‖ := by simp only [norm_mul]
    have hS_eq :
        ∑ k ∈ Finset.univ.erase a, ‖A a k‖ * ‖v k‖
        = ∑ k ∈ Finset.univ.erase a, ‖A a k‖ * M :=
      le_antisymm hS1_le_S2 (le_trans hle2 hS0_le_S1)
    have hdiff :
        ∑ k ∈ Finset.univ.erase a, (‖A a k‖ * M - ‖A a k‖ * ‖v k‖) = 0 := by
      rw [Finset.sum_sub_distrib, ← hS_eq]
      exact sub_self _
    have hdiff' :
        ∑ k ∈ Finset.univ.erase a, ‖A a k‖ * (M - ‖v k‖) = 0 := by
      simpa only [mul_sub] using hdiff
    have hterm_zero : ∀ k ∈ Finset.univ.erase a, ‖A a k‖ * (M - ‖v k‖) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => mul_nonneg (norm_nonneg (A a k)) (sub_nonneg.mpr (hmax_le k)))).mp hdiff'
    have hb_mem : b ∈ Finset.univ.erase a :=
      Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
    have hterm := hterm_zero b hb_mem
    have hnorm_ne : ‖A a b‖ ≠ 0 := norm_ne_zero_iff.mpr hAb
    have hsub : M - ‖v b‖ = 0 := (mul_eq_zero.mp hterm).resolve_left hnorm_ne
    linarith
  have hprop_rtg : ∀ a b : Fin n,
      Relation.ReflTransGen (fun a b : Fin n => a ≠ b ∧ A a b ≠ 0) a b →
      ‖v a‖ = M → ‖v b‖ = M := by
    intro a b h
    induction h with
    | refl => intro h; exact h
    | tail _ hstep ih =>
        intro hva
        exact hprop _ _ hstep.1 hstep.2 (ih hva)
  obtain ⟨i₀, hi₀⟩ := hStrict
  have hvi0 : ‖v i₀‖ = M := hprop_rtg i_max i₀ (hIrr i_max i₀) hM_eq
  have hbound_i0 := hbound i₀ hvi0
  have hlt : (∑ k ∈ Finset.univ.erase i₀, ‖A i₀ k‖) * M < ‖A i₀ i₀‖ * M :=
    mul_lt_mul_of_pos_right hi₀ hMpos
  exact (not_lt_of_ge hbound_i0) hlt

end Taussky
