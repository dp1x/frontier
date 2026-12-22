import Mathlib

open scoped BigOperators
open Finset

namespace MacMahon

variable {R : Type*} [CommRing R] {n : ℕ}

/-! ## Multinomial expansion

The `k`-th power of a finite sum is the sum over all functions `Fin k → κ` of the
product of the chosen letters.  Used to expand
`∏ i, (∑ j, C (A i j) * X j) ^ (m i)` into a sum over dart families. -/

lemma sum_pow_eq_sum {S : Type*} [CommSemiring S] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : κ → S) (k : ℕ) :
    (∑ j, f j) ^ k = ∑ g : Fin k → κ, ∏ d, f (g d) := by
  rw [← Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma prod_pow_eq_sum {S ι κ : Type*} [CommSemiring S] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (f : ι → κ → S) (m : ι → ℕ) :
    (∏ i, (∑ j, f i j) ^ (m i)) =
      ∑ g : (i : ι) → Fin (m i) → κ, ∏ i, ∏ d, f i (g i d) := by
  simp_rw [sum_pow_eq_sum]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-! ## Content of a dart family -/

/-- A dart is a pair `(i, d)` of a vertex `i` and one of the `m i` positions at it.
A family of words `W` assigns a head `W i d` to every dart.  Its content is the
finitely supported function counting how many darts point at each vertex. -/
def content {m : Fin n → ℕ} (W : (i : Fin n) → Fin (m i) → Fin n) : Fin n →₀ ℕ :=
  ∑ i, ∑ d : Fin (m i), Finsupp.single (W i d) 1

lemma content_apply {m : Fin n → ℕ} (W : (i : Fin n) → Fin (m i) → Fin n) (j : Fin n) :
    content W j = ∑ i, (Finset.univ.filter (fun d : Fin (m i) => W i d = j)).card := by
  simp only [content, Finset.sum_apply, Finsupp.single_apply, Finset.card_filter]

lemma content_congr {m : Fin n → ℕ} {W W' : (i : Fin n) → Fin (m i) → Fin n}
    (h : ∀ i d, W i d = W' i d) : content W = content W' := by
  simp only [content]
  congr 1 with i
  congr 1 with d
  rw [h]

/-- The product of variables over all darts is the product of `X j` raised to the
content. -/
lemma prod_X_eq {m : Fin n →₀ ℕ} (W : (i : Fin n) → Fin (m i) → Fin n) :
    (∏ i, ∏ d, (MvPowerSeries.X (W i d) : MvPowerSeries (Fin n) R))
      = ∏ j, MvPowerSeries.X j ^ (content W j) := by
  have h : ∀ i, (∏ d : Fin (m i), (MvPowerSeries.X (W i d) : MvPowerSeries (Fin n) R))
      = ∏ j, MvPowerSeries.X j ^
          ((Finset.univ.filter (fun d : Fin (m i) => W i d = j)).card) := by
    intro i
    rw [← Finset.prod_fiberwise (Finset.univ : Finset (Fin (m i))) (W i)
      (fun d => (MvPowerSeries.X (W i d) : MvPowerSeries (Fin n) R))]
    apply Finset.prod_congr rfl
    intro j _
    calc (∏ d ∈ Finset.univ.filter (fun d : Fin (m i) => W i d = j), MvPowerSeries.X (W i d))
        = ∏ _d ∈ Finset.univ.filter (fun d : Fin (m i) => W i d = j), MvPowerSeries.X j := by
          apply Finset.prod_congr rfl
          intro d hd
          rw [(Finset.mem_filter.mp hd).2]
      _ = MvPowerSeries.X j ^ ((Finset.univ.filter (fun d : Fin (m i) => W i d = j)).card) :=
          Finset.prod_const
  simp_rw [h]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  rw [← Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [content_apply]

/-- `∏ j, X j ^ c j` is the monomial `X ^ c`. -/
lemma prod_X_pow_eq_monomial (c : Fin n →₀ ℕ) :
    (∏ j, (MvPowerSeries.X j : MvPowerSeries (Fin n) R) ^ (c j))
      = MvPowerSeries.monomial c 1 := by
  have hsum : (∑ j, Finsupp.single j (c j)) = c := by
    ext j
    simp [Finsupp.single_apply, Finset.sum_ite_eq]
  rw [← hsum, MvPowerSeries.prod_monomial]
  simp only [MvPowerSeries.X_pow_eq, mul_one]

lemma coeff_prod_X {m : Fin n →₀ ℕ} (W : (i : Fin n) → Fin (m i) → Fin n) :
    MvPowerSeries.coeff m
        (∏ i, ∏ d, (MvPowerSeries.X (W i d) : MvPowerSeries (Fin n) R))
      = if content W = m then 1 else 0 := by
  rw [prod_X_eq, prod_X_pow_eq_monomial]
  classical
  rw [MvPowerSeries.coeff_monomial]

/-- The `m`-th coefficient of `∏ i, (∑ j, C (A i j) * X j) ^ (m i)` is the sum over
dart families of prescribed content of the product of the corresponding entries of `A`. -/
lemma coeff_prod_pow (A : Matrix (Fin n) (Fin n) R) (m : Fin n →₀ ℕ) :
    MvPowerSeries.coeff m
        (∏ i, (∑ j, MvPowerSeries.C (A i j) * MvPowerSeries.X j) ^ (m i))
      = ∑ W : (i : Fin n) → Fin (m i) → Fin n,
          if content W = m then ∏ i, ∏ d, A i (W i d) else 0 := by
  classical
  rw [prod_pow_eq_sum (fun i j => MvPowerSeries.C (A i j) * MvPowerSeries.X j)
    (fun i => m i)]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro W _
  have h1 : (∏ i, ∏ d : Fin (m i),
      (MvPowerSeries.C (A i (W i d)) * MvPowerSeries.X (W i d)))
      = MvPowerSeries.C (∏ i, ∏ d : Fin (m i), A i (W i d)) *
        ∏ i, ∏ d : Fin (m i), (MvPowerSeries.X (W i d) : MvPowerSeries (Fin n) R) := by
    simp only [Finset.prod_mul_distrib]
    rw [map_prod]
  rw [h1, MvPowerSeries.coeff_C_mul, coeff_prod_X]
  split <;> simp

end MacMahon
