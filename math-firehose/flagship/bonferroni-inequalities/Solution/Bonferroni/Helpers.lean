import Mathlib

open scoped BigOperators

/-- The `r`-th inclusion-exclusion intersection sum `S_r = ∑_{|S|=r} |{x ∈ ⋃ A | ∀ i ∈ S, x ∈ A i}|`.
    For `r ≥ 1`, this equals `∑_{|S|=r} |⋂_{i ∈ S} A i|`. -/
def bonfSum {α : Type*} [DecidableEq α] {m : ℕ}
    (A : Fin m → Finset α) (r : ℕ) : ℤ :=
  ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
    (((Finset.univ.biUnion A).filter fun x => ∀ i ∈ S, x ∈ A i).card : ℤ)

/-- Truncated alternating inclusion-exclusion sum of order `k`:
    `∑_{r = 1}^{k} (-1)^(r - 1) * S_r`. -/
def bonfPartial {α : Type*} [DecidableEq α] {m : ℕ}
    (A : Fin m → Finset α) (k : ℕ) : ℤ :=
  ∑ r ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (r - 1) * bonfSum A r

namespace Bonferroni

lemma alt_choose_eq (D k : ℕ) (hD : 1 ≤ D) :
    (-1 : ℤ) ^ k * (1 - ∑ r ∈ Finset.Icc 1 k,
      (-1 : ℤ) ^ (r - 1) * (Nat.choose D r : ℤ)) = (Nat.choose (D - 1) k : ℤ) := by
  induction k with
  | zero =>
      have h0 : Finset.Icc 1 0 = (∅ : Finset ℕ) := by simp
      rw [h0]
      simp
  | succ k ih =>
      let T : ℤ := ∑ r ∈ Finset.Icc 1 k,
        (-1 : ℤ) ^ (r - 1) * (Nat.choose D r : ℤ)
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
      have hsucc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hsum : ∑ r ∈ Finset.Icc 1 (k + 1),
          (-1 : ℤ) ^ (r - 1) * (Nat.choose D r : ℤ) =
          (-1 : ℤ) ^ k * (Nat.choose D (k + 1) : ℤ) + T := by
        rw [hsucc, Finset.sum_insert hnotmem]
        dsimp [T]
        ring_nf
      rw [hsum]
      have hq2 : ((-1 : ℤ) ^ k) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      have hp : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := by rw [pow_succ]; ring
      have hstep : (-1 : ℤ) ^ (k + 1) *
          (1 - ((-1 : ℤ) ^ k * (Nat.choose D (k + 1) : ℤ) + T)) =
          -((-1 : ℤ) ^ k * (1 - T)) + (Nat.choose D (k + 1) : ℤ) := by
        rw [hp]
        have hcalc : -((-1 : ℤ) ^ k) *
            (1 - ((-1 : ℤ) ^ k * (Nat.choose D (k + 1) : ℤ) + T)) =
            -((-1 : ℤ) ^ k * (1 - T)) + ((-1 : ℤ) ^ k) ^ 2 *
              (Nat.choose D (k + 1) : ℤ) := by ring
        rw [hcalc, hq2, one_mul]
      rw [hstep]
      have hih : (-1 : ℤ) ^ k * (1 - T) = (Nat.choose (D - 1) k : ℤ) := ih
      rw [hih]
      have hD' : D = (D - 1) + 1 := by omega
      have hchoose := Nat.choose_succ_succ (D - 1) k
      rw [← hD'] at hchoose
      have hchooseZ : (Nat.choose D (k + 1) : ℤ) =
          (Nat.choose (D - 1) k : ℤ) + (Nat.choose (D - 1) (k + 1) : ℤ) := by
        exact_mod_cast hchoose
      linarith

lemma card_filter_int {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p] :
    ((s.filter p).card : ℤ) = ∑ x ∈ s, if p x then (1 : ℤ) else 0 := by
  rw [Finset.card_eq_sum_ones]
  push_cast
  rw [Finset.sum_filter]

lemma bonfSum_eq_sum_choose {α : Type*} [DecidableEq α] {m : ℕ}
    (A : Fin m → Finset α) (r : ℕ) :
    bonfSum A r = ∑ x ∈ Finset.univ.biUnion A,
      (Nat.choose ((Finset.univ.filter fun i : Fin m => x ∈ A i).card) r : ℤ) := by
  classical
  let U : Finset α := Finset.univ.biUnion A
  unfold bonfSum
  calc
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
        (((U.filter fun x => ∀ i ∈ S, x ∈ A i).card : ℤ))
        = ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
            ∑ x ∈ U, (if ∀ i ∈ S, x ∈ A i then (1 : ℤ) else 0) := by
          apply Finset.sum_congr rfl
          intro S hS
          exact card_filter_int U (fun x => ∀ i ∈ S, x ∈ A i)
    _ = ∑ x ∈ U, ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
            (if ∀ i ∈ S, x ∈ A i then (1 : ℤ) else 0) := by
          rw [Finset.sum_comm]
    _ = ∑ x ∈ U,
          (Nat.choose ((Finset.univ.filter fun i : Fin m => x ∈ A i).card) r : ℤ) := by
          apply Finset.sum_congr rfl
          intro x hx
          have hfilter : ((Finset.univ : Finset (Fin m)).powersetCard r).filter
                (fun S => ∀ i ∈ S, x ∈ A i) =
              (Finset.univ.filter fun i : Fin m => x ∈ A i).powersetCard r := by
            ext S
            simp only [Finset.mem_filter, Finset.mem_powersetCard]
            constructor
            · rintro ⟨hS, hxS⟩
              refine ⟨?_, hS.2⟩
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact hxS i hi
            · rintro ⟨hsub, hcard⟩
              refine ⟨⟨Finset.subset_univ _, hcard⟩, ?_⟩
              intro i hi
              exact (Finset.mem_filter.mp (hsub hi)).2
          have hsum : ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
                (if ∀ i ∈ S, x ∈ A i then (1 : ℤ) else 0)
              = (((Finset.univ : Finset (Fin m)).powersetCard r).filter
                  (fun S => ∀ i ∈ S, x ∈ A i)).card := by
            rw [← Finset.sum_filter]
            simp
          rw [hsum, hfilter, Finset.card_powersetCard]

end Bonferroni
