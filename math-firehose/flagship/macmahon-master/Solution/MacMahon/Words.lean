import Solution.MacMahon.Basic

open scoped BigOperators
open Finset

namespace MacMahon

variable {R : Type*} [CommRing R] {n : ℕ}

noncomputable section

/-! ## Multinomial expansion

The `k`-th power of a finite sum is the sum over all functions `Fin k → κ` of the
product of the chosen letters.  Used to expand
`∏ i, (∑ j, C (A i j) * X j) ^ (m i)` into a sum over dart families. -/

lemma sum_pow_eq_sum {S : Type*} [CommSemiring S] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : κ → S) (k : ℕ) :
    (∑ j, f j) ^ k = ∑ g : Fin k → κ, ∏ d, f (g d) := by
  have h : (∑ j, f j) ^ k = ∏ _d : Fin k, ∑ j, f j := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h, Finset.prod_univ_sum, Fintype.piFinset_univ]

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
  classical
  have inner : ∀ (i : Fin n) (t : Finset (Fin (m i))),
      (∑ d ∈ t, Finsupp.single (W i d) (1 : ℕ)) j
        = (t.filter (fun d => W i d = j)).card := by
    intro i t
    induction t using Finset.induction_on with
    | empty => simp
    | insert b t hb ih =>
      have hadd : ((Finsupp.single (W i b) (1 : ℕ) : Fin n →₀ ℕ)
          + (∑ d ∈ t, (Finsupp.single (W i d) 1 : Fin n →₀ ℕ))) j
          = (Finsupp.single (W i b) (1 : ℕ) : Fin n →₀ ℕ) j
            + (∑ d ∈ t, (Finsupp.single (W i d) 1 : Fin n →₀ ℕ)) j := by
        rw [Finsupp.add_apply]
      rw [Finset.sum_insert hb, hadd, ih, Finset.filter_insert]
      split_ifs with h
      · rw [Finsupp.single_apply, ite_eq_left h, Finset.card_insert_of_notMem]
        · omega
        · simp [hb]
      · rw [Finsupp.single_apply, ite_eq_right h, zero_add]
  have outer : ∀ (s : Finset (Fin n)),
      (∑ i ∈ s, ∑ d : Fin (m i), Finsupp.single (W i d) (1 : ℕ)) j
        = ∑ i ∈ s, (Finset.univ.filter (fun d : Fin (m i) => W i d = j)).card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hadd : (((∑ d : Fin (m a), Finsupp.single (W a d) (1 : ℕ) : Fin n →₀ ℕ))
            + (∑ i ∈ s, ∑ d : Fin (m i), (Finsupp.single (W i d) 1 : Fin n →₀ ℕ))) j
          = (∑ d : Fin (m a), (Finsupp.single (W a d) (1 : ℕ) : Fin n →₀ ℕ)) j
            + (∑ i ∈ s, ∑ d : Fin (m i), (Finsupp.single (W i d) 1 : Fin n →₀ ℕ)) j := by
        rw [Finsupp.add_apply]
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih, inner a Finset.univ]
  simp only [content]
  simpa using outer Finset.univ

lemma content_congr {m : Fin n → ℕ} {W W' : (i : Fin n) → Fin (m i) → Fin n}
    (h : ∀ i d, W i d = W' i d) : content W = content W' := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  rw [h i d]

/-- The product of variables over all darts is the product of `X j` raised to the
content. -/
lemma prod_X_eq {m : Fin n →₀ ℕ} (W : (i : Fin n) → Fin (m i) → Fin n) :
    (∏ i, ∏ d, (MvPowerSeries.X (W i d) : MvPowerSeries (Fin n) R))
      = ∏ j, MvPowerSeries.X j ^ (content W j) := by
  classical
  have h : ∀ i, (∏ d : Fin (m i), (MvPowerSeries.X (W i d) : MvPowerSeries (Fin n) R))
      = ∏ j, MvPowerSeries.X j ^
          ((Finset.univ.filter (fun d : Fin (m i) => W i d = j)).card) := by
    intro i
    rw [← Finset.prod_fiberwise (Finset.univ : Finset (Fin (m i))) (W i)
      (fun d => (MvPowerSeries.X (W i d) : MvPowerSeries (Fin n) R))]
    apply Finset.prod_congr rfl
    intro j _
    calc (∏ d ∈ Finset.univ.filter (fun d : Fin (m i) => W i d = j), MvPowerSeries.X (W i d))
        = ∏ _d ∈ Finset.univ.filter (fun d : Fin (m i) => W i d = j), MvPowerSeries.X j :=
          Finset.prod_congr rfl fun d hd => by rw [(Finset.mem_filter.mp hd).2]
      _ = MvPowerSeries.X j ^ ((Finset.univ.filter (fun d : Fin (m i) => W i d = j)).card) :=
          Finset.prod_eq_pow_card (fun _ _ => rfl)
  simp_rw [h]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  rw [content_apply, Finset.prod_pow_eq_pow_sum]

/-- `∏ j, X j ^ c j` is the monomial `X ^ c`. -/
lemma prod_X_pow_eq_monomial (c : Fin n →₀ ℕ) :
    (∏ j, (MvPowerSeries.X j : MvPowerSeries (Fin n) R) ^ (c j))
      = MvPowerSeries.monomial c 1 := by
  simp only [MvPowerSeries.X_pow_eq]
  rw [MvPowerSeries.prod_monomial]
  have hsum : (∑ j, Finsupp.single j (c j)) = c := by
    ext j
    simp
  rw [hsum, Finset.prod_const_one]

lemma coeff_prod_X {m : Fin n →₀ ℕ} (W : (i : Fin n) → Fin (m i) → Fin n) :
    MvPowerSeries.coeff m
        (∏ i, ∏ d, (MvPowerSeries.X (W i d) : MvPowerSeries (Fin n) R))
      = if m = content W then 1 else 0 := by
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
    simp only [← map_prod]
  rw [h1, MvPowerSeries.coeff_C_mul, coeff_prod_X]
  by_cases h : m = content W
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm), mul_zero]

end

end MacMahon
