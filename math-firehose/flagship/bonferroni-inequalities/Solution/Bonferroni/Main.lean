import Solution.Bonferroni.Helpers

namespace Bonferroni

theorem bonferroni_full_aux {α : Type*} [DecidableEq α] {m : ℕ}
    (A : Fin m → Finset α) (k : ℕ) :
    let U := Finset.univ.biUnion A
    let d : α → ℕ := fun x => (Finset.univ.filter fun i : Fin m => x ∈ A i).card
    ((-1 : ℤ) ^ k * ((U.card : ℤ) - bonfPartial A k) =
      ∑ x ∈ U, (Nat.choose (d x - 1) k : ℤ)) ∧
    (Odd k → (U.card : ℤ) ≤ bonfPartial A k) ∧
    (Even k → bonfPartial A k ≤ (U.card : ℤ)) := by
  classical
  dsimp only
  let U : Finset α := Finset.univ.biUnion A
  let d : α → ℕ := fun x => (Finset.univ.filter fun i : Fin m => x ∈ A i).card
  have hd : ∀ x ∈ U, 1 ≤ d x := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨i, -, hxi⟩ := hx
    have hmem : i ∈ Finset.univ.filter (fun i : Fin m => x ∈ A i) := by
      simp [hxi]
    exact Finset.card_pos.mpr ⟨i, hmem⟩
  have hpart : bonfPartial A k = ∑ x ∈ U, ∑ r ∈ Finset.Icc 1 k,
      (-1 : ℤ) ^ (r - 1) * (Nat.choose (d x) r : ℤ) := by
    unfold bonfPartial
    calc
      ∑ r ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (r - 1) * bonfSum A r
          = ∑ r ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (r - 1) *
              ∑ x ∈ U, (Nat.choose (d x) r : ℤ) := by
            apply Finset.sum_congr rfl
            intro r hr
            rw [bonfSum_eq_sum_choose]
      _ = ∑ r ∈ Finset.Icc 1 k, ∑ x ∈ U,
              (-1 : ℤ) ^ (r - 1) * (Nat.choose (d x) r : ℤ) := by
            apply Finset.sum_congr rfl
            intro r hr
            rw [Finset.mul_sum]
      _ = ∑ x ∈ U, ∑ r ∈ Finset.Icc 1 k,
              (-1 : ℤ) ^ (r - 1) * (Nat.choose (d x) r : ℤ) := Finset.sum_comm
  have hcardU : ((U.card : ℤ)) = ∑ x ∈ U, (1 : ℤ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hrem : (-1 : ℤ) ^ k * ((U.card : ℤ) - bonfPartial A k) =
      ∑ x ∈ U, (Nat.choose (d x - 1) k : ℤ) := by
    rw [hpart, hcardU, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    exact alt_choose_eq (d x) k (hd x hx)
  have hnonneg : (0 : ℤ) ≤ ∑ x ∈ U, (Nat.choose (d x - 1) k : ℤ) :=
    Finset.sum_nonneg (fun x hx => by positivity)
  refine ⟨hrem, ?_, ?_⟩
  · intro hk
    have hneg : (-1 : ℤ) ^ k = -1 := hk.neg_one_pow
    have h := hnonneg
    rw [← hrem, hneg] at h
    linarith
  · intro hk
    have hpos : (-1 : ℤ) ^ k = 1 := hk.neg_one_pow
    have h := hnonneg
    rw [← hrem, hpos] at h
    linarith

end Bonferroni
