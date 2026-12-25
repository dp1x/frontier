import Mathlib
import Solution.Muirhead.Majorize
import Solution.Muirhead.TTransform

open scoped BigOperators

lemma orderEmb_apply_val_ge {K n : ℕ} (e : Fin K ↪o Fin n) (j : Fin K) :
    j.val ≤ (e j).val := by
  rcases K with _ | K
  · exact Fin.elim0 j
  induction j using Fin.induction with
  | zero => exact Nat.zero_le _
  | succ j ih =>
      have hlt_fin : j.castSucc < j.succ := by
        rw [Fin.lt_def]
        change j.val < j.val + 1
        omega
      have hlt : (e j.castSucc).val < (e j.succ).val := e.strictMono hlt_fin
      have ih' : j.val ≤ (e j.castSucc).val := ih
      change j.val + 1 ≤ (e j.succ).val
      omega

lemma card_filter_val_lt {n K : ℕ} (hK : K ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < K)).card = K := by
  classical
  have hPmap : Finset.univ.map (Fin.castLEOrderEmb hK).toEmbedding =
      Finset.univ.filter (fun i : Fin n => i.val < K) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨j, rfl⟩
      exact j.isLt
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  rw [← hPmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma prefixSum_eq_sum_fin {n : ℕ} (u : Fin n → ℝ) {K : ℕ} (hK : K ≤ n) :
    prefixSum u K = ∑ j : Fin K, u (Fin.castLE hK j) := by
  classical
  let P : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < K)
  have hPmap : Finset.univ.map (Fin.castLEOrderEmb hK).toEmbedding = P := by
    ext i
    simp only [P, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨j, rfl⟩
      exact j.isLt
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  unfold prefixSum
  change (∑ i ∈ P, u i) = ∑ j : Fin K, u (Fin.castLE hK j)
  rw [← hPmap, Finset.sum_map]
  rfl

lemma sum_le_prefix_of_card {n : ℕ} {q : Fin n → ℝ} (hq : Antitone q)
    (T : Finset (Fin n)) {K : ℕ} (hTK : T.card = K) (hK : K ≤ n) :
    (∑ i ∈ T, q i) ≤ prefixSum q K := by
  classical
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · subst hK0
    have hT : T = ∅ := Finset.card_eq_zero.mp hTK
    rw [hT, prefixSum_zero]
    simp
  let eT : Fin K ↪o Fin n := T.orderEmbOfFin hTK
  have hsumT : (∑ i ∈ T, q i) = ∑ j : Fin K, q (eT j) := by
    have hmap : Finset.univ.map eT.toEmbedding = T :=
      Finset.map_orderEmbOfFin_univ T hTK
    rw [← hmap, Finset.sum_map]
    rfl
  rw [hsumT, prefixSum_eq_sum_fin q hK]
  refine Finset.sum_le_sum ?_
  intro j _
  apply hq
  exact Fin.le_def.mpr (orderEmb_apply_val_ge eT j)

lemma card_preimage_filter_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) {K : ℕ} (hK : K ≤ n) :
    (Finset.univ.filter (fun i : Fin n => (σ i).val < K)).card = K := by
  classical
  let P : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val < K)
  let T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (σ i).val < K)
  have hTimg : T.image σ = P := by
    ext j
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hiv : (σ i).val < K := (Finset.mem_filter.mp hi).2
      simp [P, hiv]
    · intro hj
      have hjv : j.val < K := (Finset.mem_filter.mp hj).2
      refine ⟨σ.symm j, ?_, by simp⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa using hjv
  have hPcard : P.card = K := by
    dsimp [P]
    exact card_filter_val_lt hK
  have hTcard : T.card = P.card := by
    rw [← hTimg]
    exact (Finset.card_image_of_injective T σ.injective).symm
  exact hTcard.trans hPcard
