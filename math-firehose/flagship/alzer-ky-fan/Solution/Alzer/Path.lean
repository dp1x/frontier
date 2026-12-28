import Solution.Alzer.Helpers

open scoped BigOperators

namespace Alzer

lemma sum_ite_two {n : ℕ} (i j : Fin n) (hij : i ≠ j) (a b : ℝ) :
    (∑ k : Fin n, if k = i then a else if k = j then b else 0) = a + b := by
  classical
  have hrest : (∑ k ∈ (Finset.univ : Finset (Fin n)).erase i,
      (if k = i then a else if k = j then b else 0)) = b := by
    have h := Finset.sum_eq_single (s := (Finset.univ : Finset (Fin n)).erase i)
      (f := fun k => if k = i then a else if k = j then b else 0) j
      (fun k hk hkj => by
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        simp [hki, hkj])
      (fun hjnot => by
        exact absurd (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) hjnot)
    simpa [hij.symm] using h
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun k => if k = i then a else if k = j then b else 0) (Finset.mem_univ i)
  rw [← hsplit, hrest]
  simp

noncomputable def bumpPath {n : ℕ} (i j : Fin n) (z : Fin n → ℝ) (ε : ℝ) : Fin n → ℝ :=
  fun k => z k + (if k = i then ε else if k = j then -ε else 0)

lemma bumpPath_zero {n : ℕ} (i j : Fin n) (z : Fin n → ℝ) :
    bumpPath i j z 0 = z := by
  funext k
  simp [bumpPath]

lemma bumpPath_at_i {n : ℕ} (i j : Fin n) (z : Fin n → ℝ) (ε : ℝ) :
    bumpPath i j z ε i = z i + ε := by
  simp [bumpPath]

lemma bumpPath_at_j {n : ℕ} {i j : Fin n} (hij : i ≠ j) (z : Fin n → ℝ) (ε : ℝ) :
    bumpPath i j z ε j = z j - ε := by
  simp [bumpPath, hij.symm]
  ring

lemma sum_bumpPath {n : ℕ} (i j : Fin n) (hij : i ≠ j) (z : Fin n → ℝ) (t : ℝ) :
    (∑ k : Fin n, bumpPath i j z t k) = ∑ k : Fin n, z k := by
  have hfun : (fun k : Fin n => bumpPath i j z t k) =
      fun k => z k + (if k = i then t else if k = j then -t else 0) := by
    funext k
    dsimp [bumpPath]
  rw [hfun, Finset.sum_add_distrib, sum_ite_two i j hij t (-t)]
  ring

lemma bumpPath_prod_eq {n : ℕ} (i j : Fin n) (hij : i ≠ j) (z : Fin n → ℝ) (ε : ℝ) :
    (∏ k : Fin n, bumpPath i j z ε k) =
      (z i + ε) * (z j - ε) * (∏ k ∈ (Finset.univ.erase i).erase j, z k) := by
  classical
  have hj_erase_i : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have h1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
    (fun k => bumpPath i j z ε k) (Finset.mem_univ i)
  rw [← h1]
  have h2 := Finset.mul_prod_erase ((Finset.univ : Finset (Fin n)).erase i)
    (fun k => bumpPath i j z ε k) hj_erase_i
  rw [← h2]
  have h_i : bumpPath i j z ε i = z i + ε := bumpPath_at_i i j z ε
  have h_j : bumpPath i j z ε j = z j - ε := bumpPath_at_j hij z ε
  have h_rest : (∏ k ∈ ((Finset.univ : Finset (Fin n)).erase i).erase j,
      bumpPath i j z ε k) = ∏ k ∈ ((Finset.univ : Finset (Fin n)).erase i).erase j, z k := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hk_erase_i : k ∈ (Finset.univ : Finset (Fin n)).erase i :=
      (Finset.mem_erase.mp hk).2
    have hki : k ≠ i := (Finset.mem_erase.mp hk_erase_i).1
    simp [bumpPath, hki, hkj]
  rw [h_i, h_j, h_rest]
  ring

end Alzer
