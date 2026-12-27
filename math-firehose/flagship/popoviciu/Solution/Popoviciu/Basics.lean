import Mathlib

open scoped BigOperators

def prefixSum {n : ℕ} (u : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), u i

noncomputable def diffSet {n : ℕ} (q p : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i : Fin n => q i ≠ p i)

noncomputable def diffCount {n : ℕ} (q p : Fin n → ℝ) : ℕ :=
  (diffSet q p).card

lemma mem_diffSet {n : ℕ} (q p : Fin n → ℝ) (i : Fin n) :
    i ∈ diffSet q p ↔ q i ≠ p i := by
  classical
  simp [diffSet]

lemma prefixSum_zero {n : ℕ} (u : Fin n → ℝ) : prefixSum u 0 = 0 := by
  simp [prefixSum]

lemma prefixSum_succ {n : ℕ} (u : Fin n → ℝ) {m : ℕ} (hm : m < n) :
    prefixSum u (m + 1) = prefixSum u m + u ⟨m, hm⟩ := by
  classical
  unfold prefixSum
  have hset : Finset.univ.filter (fun i : Fin n => i.val < m + 1) =
      insert ⟨m, hm⟩ (Finset.univ.filter (fun i : Fin n => i.val < m)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hi
      by_cases h : i.val < m
      · exact Or.inr h
      · left
        apply Fin.ext
        change i.val = m
        omega
    · rintro (h | h)
      · subst h
        simp
      · omega
  rw [hset, Finset.sum_insert]
  · ring
  · simp [Finset.mem_filter]

lemma prefixSum_full {n : ℕ} (u : Fin n → ℝ) {m : ℕ} (hm : n ≤ m) :
    prefixSum u m = ∑ i : Fin n, u i := by
  classical
  unfold prefixSum
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun _ => trivial, fun _ => lt_of_lt_of_le i.isLt hm⟩

lemma prefixSum_sub_eq_sum {n : ℕ} (q p : Fin n → ℝ) (K : ℕ) :
    prefixSum p K - prefixSum q K =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < K), (p i - q i) := by
  unfold prefixSum
  rw [← Finset.sum_sub_distrib]

lemma sum_split_two {n : ℕ} (u : Fin n → ℝ) {j k : Fin n} (hjk : j ≠ k) :
    (∑ i : Fin n, u i) =
      (∑ i ∈ (Finset.univ.erase j).erase k, u i) + u j + u k := by
  rw [← Finset.add_sum_erase Finset.univ u (Finset.mem_univ j)]
  have hk : k ∈ Finset.univ.erase j :=
    Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase j) u hk]
  ring

lemma sum_eq_sum_add_two {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℝ)
    {j k : α} (hjk : j ≠ k) (hj : j ∈ S) (hk : k ∈ S) :
    (∑ x ∈ S, f x) =
      f j + f k + ∑ x ∈ (S.erase j).erase k, f x := by
  rw [← Finset.add_sum_erase S f hj]
  have hk' : k ∈ S.erase j := Finset.mem_erase.mpr ⟨hjk.symm, hk⟩
  rw [← Finset.add_sum_erase (S.erase j) f hk']
  ring

lemma eq_of_forall_le_of_sum_eq {n : ℕ} {q p : Fin n → ℝ}
    (hle : ∀ i, q i ≤ p i) (hsum : ∑ i, q i = ∑ i, p i) : q = p := by
  funext i
  have hzero : (∑ j : Fin n, (p j - q j)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ p j - q j :=
    fun j _ => sub_nonneg.mpr (hle j)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero i (Finset.mem_univ i)
  linarith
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
noncomputable def tTrans {n : ℕ} (p : Fin n → ℝ) (j k : Fin n) (t : ℝ) : Fin n → ℝ :=
  Function.update (Function.update p j ((1 - t) * p j + t * p k)) k
    (t * p j + (1 - t) * p k)

lemma tTrans_apply_j {n : ℕ} (p : Fin n → ℝ) {j k : Fin n} (hjk : j ≠ k) (t : ℝ) :
    tTrans p j k t j = (1 - t) * p j + t * p k := by
  unfold tTrans
  rw [Function.update_of_ne hjk, Function.update_self]

lemma tTrans_apply_k {n : ℕ} (p : Fin n → ℝ) {j k : Fin n} (_hjk : j ≠ k) (t : ℝ) :
    tTrans p j k t k = t * p j + (1 - t) * p k := by
  unfold tTrans
  rw [Function.update_self]

lemma tTrans_apply_of_ne {n : ℕ} (p : Fin n → ℝ) {j k i : Fin n} (t : ℝ)
    (hij : i ≠ j) (hik : i ≠ k) :
    tTrans p j k t i = p i := by
  unfold tTrans
  rw [Function.update_of_ne hik, Function.update_of_ne hij]

lemma tTrans_sum {n : ℕ} (p : Fin n → ℝ) {j k : Fin n} (hjk : j ≠ k) (t : ℝ) :
    (∑ i : Fin n, tTrans p j k t i) = ∑ i : Fin n, p i := by
  rw [sum_split_two (tTrans p j k t) hjk, sum_split_two p hjk]
  have hother : (∑ i ∈ (Finset.univ.erase j).erase k, tTrans p j k t i) =
      ∑ i ∈ (Finset.univ.erase j).erase k, p i := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    exact tTrans_apply_of_ne p t hij hik
  rw [hother, tTrans_apply_j p hjk t, tTrans_apply_k p hjk t]
  ring
