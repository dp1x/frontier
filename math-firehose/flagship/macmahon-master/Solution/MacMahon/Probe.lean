import Mathlib

open scoped BigOperators
open Finset

namespace MacMahon

variable {R : Type*} [CommRing R] {n : ℕ}

/-! Temporary API probe: each `example` tests one name/signature. -/

-- Finsupp addition application
example (f g : Fin 3 →₀ ℕ) (j : Fin 3) : (f + g) j = f j + g j := rfl
example (f g : Fin 3 →₀ ℕ) (j : Fin 3) : (f + g) j = f j + g j := by rw [Finsupp.add_apply]
example (f g : Fin 3 →₀ ℕ) (j : Fin 3) : (f + g) j = f j + g j := by simp

-- Finsupp.single_apply convention
example (a c : Fin 3) (b : ℕ) : (Finsupp.single a b : Fin 3 →₀ ℕ) c = if a = c then b else 0 :=
  Finsupp.single_apply
example (a c : Fin 3) (b : ℕ) : (Finsupp.single a b : Fin 3 →₀ ℕ) c = if c = a then b else 0 := by
  simp [Finsupp.single_apply]

-- product lemmas
example (s : Finset (Fin 3)) (f : Fin 3 → ℕ) (b : ℕ) (h : ∀ x ∈ s, f x = b) :
    ∏ x ∈ s, f x = b ^ s.card := Finset.prod_eq_pow_card s f b h
example (s : Finset (Fin 3)) (a : ℕ) (f : Fin 3 → ℕ) :
    (∏ i ∈ s, a ^ f i) = a ^ (∑ i ∈ s, f i) := Finset.prod_pow_eq_pow_sum
example (s : Finset (Fin 3)) (f : Fin 3 → ℕ) :
    ∏ i ∈ s.attach, f i = ∏ i ∈ s, f i := Finset.prod_attach s f

-- powerset
example (s : Finset (Fin 3)) (k : ℕ) (h : s ∈ Finset.univ.powersetCard k) :
    s ⊆ Finset.univ ∧ s.card = k := (Finset.mem_powersetCard.mp h)
example : (Finset.univ : Finset (Fin 3)).powerset = Finset.univ := Finset.powerset_univ
example (f : Finset (Fin 3) → ℕ) :
    (∑ t ∈ (Finset.univ : Finset (Fin 3)).powerset, f t) =
      ∑ j ∈ Finset.range (Fintype.card (Fin 3) + 1), ∑ t ∈ Finset.univ.powersetCard j, f t :=
  Finset.sum_powerset Finset.univ f

-- card of a Finset type
example (s : Finset (Fin 3)) : Fintype.card s = s.card := Fintype.card_coe s

-- empty
example (s : Finset (Fin 3)) : s = ∅ ↔ ∀ x, x ∉ s := Finset.eq_empty_iff_forall_not_mem

-- polynomial
example : Polynomial.evalRingHom (1 : ℕ) = Polynomial.eval 1 := Polynomial.coe_evalRingHom 1
example (p : Polynomial ℕ) : Polynomial.eval 1 p = p.sum fun e a => a * 1 ^ e := Polynomial.eval_eq_sum
example (p : Polynomial ℕ) (f : ℕ → ℕ → ℕ) : p.sum f = ∑ n ∈ p.support, f n (p.coeff n) :=
  Polynomial.sum p f

-- matrix
example (d : Fin 3 → ℕ) (i : Fin 3) : Matrix.diagonal d i i = d i := Matrix.diagonal_apply_eq d i
example (d : Fin 3 → ℕ) (i j : Fin 3) (h : i ≠ j) : Matrix.diagonal d i j = 0 :=
  Matrix.diagonal_apply_ne d h
example (M : Matrix (Fin 3) (Fin 3) ℕ) : Matrix.det (Matrix.diagonal fun i => M i i) = ∏ i, M i i :=
  Matrix.det_diagonal
example (f : ℕ →+* ℤ) (M : Matrix (Fin 3) (Fin 3) ℕ) :
    f M.det = (f.mapMatrix M).det := RingHom.map_det f M

-- Fin
example (k : ℕ) (f : Fin (k + 1) → ℕ) :
    (∑ i : Fin (k + 1), f i) = (∑ i : Fin k, f i.castSucc) + f (Fin.last k) :=
  Fin.sum_univ_castSucc f
example (k : ℕ) (f : Fin k → ℕ) (a : ℕ) : Fin.snoc f a (Fin.last k) = a := Fin.snoc_last f a
example (k : ℕ) (f : Fin k → ℕ) (a : ℕ) (i : Fin k) : Fin.snoc f a i.castSucc = f i :=
  Fin.snoc_castSucc f a i

-- MvPowerSeries
example {σ : Type*} {S : Type*} [CommSemiring S] (s : σ) (k : ℕ) :
    (MvPowerSeries.X s : MvPowerSeries σ S) ^ k = MvPowerSeries.monomial (Finsupp.single s k) 1 :=
  MvPowerSeries.X_pow_eq s k
example {σ : Type*} {S : Type*} [CommSemiring S] (f : Fin 3 → σ →₀ ℕ) (g : Fin 3 → S) :
    ∏ i, MvPowerSeries.monomial (f i) (g i) =
      MvPowerSeries.monomial (∑ i, f i) (∏ i, g i) :=
  MvPowerSeries.prod_monomial f g Finset.univ

end MacMahon
