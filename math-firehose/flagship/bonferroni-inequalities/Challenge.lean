import Mathlib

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

/-- **Bonferroni inequalities (1936)** with exact binomial remainder identity:
    for any finite family `A : Fin m → Finset α` and any `k : ℕ`, letting `d(x)` be
    the number of sets `A i` containing `x`:
    1. Exact remainder: `(-1)^k * (|⋃ A| - bonfPartial A k) = ∑_{x ∈ ⋃ A} C(d(x) - 1, k)`.
    2. Odd order `k`: `|⋃ A| ≤ bonfPartial A k`.
    3. Even order `k`: `bonfPartial A k ≤ |⋃ A|`. -/
theorem bonferroni_full {α : Type*} [DecidableEq α] {m : ℕ}
    (A : Fin m → Finset α) (k : ℕ) :
    let U := Finset.univ.biUnion A
    let d : α → ℕ := fun x => (Finset.univ.filter fun i : Fin m => x ∈ A i).card
    ((-1 : ℤ) ^ k * ((U.card : ℤ) - bonfPartial A k) =
      ∑ x ∈ U, (Nat.choose (d x - 1) k : ℤ)) ∧
    (Odd k → (U.card : ℤ) ≤ bonfPartial A k) ∧
    (Even k → bonfPartial A k ≤ (U.card : ℤ)) := by
  sorry
