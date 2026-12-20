import Mathlib

/-!
Source: https://mathoverflow.net/questions/304128

The question asks for quasi-isometric groups with distinct Tarski numbers. The source answer
points to Ershov, Golan and Sapir, who give such examples with one group a finite-index
subgroup of the other. A finite-index subgroup of a finitely generated group is quasi-isometric
to it with the word metrics.
-/

namespace OMA.S_mo_304128

open Set

def HasParadoxicalDecomposition (G : Type) [Group G] (n : ℕ) : Prop :=
  ∃ (m k : ℕ) (A : Fin m → Set G) (B : Fin k → Set G) (a : Fin m → G) (b : Fin k → G),
    m + k = n ∧ Pairwise (fun i j => Disjoint (A i) (A j)) ∧
    Pairwise (fun i j => Disjoint (B i) (B j)) ∧ (∀ i j, Disjoint (A i) (B j)) ∧
    (⋃ i, (fun x => a i * x) '' A i) = univ ∧
    (⋃ j, (fun x => b j * x) '' B j) = univ

def HasTarskiNumber (G : Type) [Group G] (n : ℕ) : Prop :=
  IsLeast {m | HasParadoxicalDecomposition G m} n

theorem main :
    ∃ (G : Type) (hG : Group G),
      letI : Group G := hG
      Group.FG G ∧ ∃ (H : Subgroup G) (m n : ℕ),
        H.FiniteIndex ∧ HasTarskiNumber G m ∧ HasTarskiNumber H n ∧ m ≠ n := by
  sorry

end OMA.S_mo_304128
