import Solution.Bonferroni.Main

/-- Root-namespace wrapper matching the locked `Challenge.lean` declaration. -/
theorem bonferroni_full {α : Type*} [DecidableEq α] {m : ℕ}
    (A : Fin m → Finset α) (k : ℕ) :
    let U := Finset.univ.biUnion A
    let d : α → ℕ := fun x => (Finset.univ.filter fun i : Fin m => x ∈ A i).card
    ((-1 : ℤ) ^ k * ((U.card : ℤ) - bonfPartial A k) =
      ∑ x ∈ U, (Nat.choose (d x - 1) k : ℤ)) ∧
    (Odd k → (U.card : ℤ) ≤ bonfPartial A k) ∧
    (Even k → bonfPartial A k ≤ (U.card : ℤ)) := by
  exact Bonferroni.bonferroni_full_aux A k
