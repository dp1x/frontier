import Mathlib

open scoped BigOperators

namespace RyserPermanent

lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] {R : Type*} [CommRing R]
    (K : Finset α) :
    ∑ T ∈ K.powerset, (-1 : R) ^ (K.card - T.card) =
      if K = ∅ then 1 else 0 := by
  classical
  induction K using Finset.induction_on with
  | empty => simp
  | insert a K ha ih =>
      rw [Finset.powerset_insert]
      have hdisj : Disjoint K.powerset (K.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro T hT1 hT2
        rw [Finset.mem_image] at hT2
        obtain ⟨T', hT', rfl⟩ := hT2
        have hTsub : insert a T' ⊆ K := Finset.mem_powerset.mp hT1
        exact ha (hTsub (Finset.mem_insert_self a T'))
      rw [Finset.sum_union hdisj]
      have hinj : Set.InjOn (fun T : Finset α => insert a T) K.powerset := by
        intro T1 hT1 T2 hT2 heq
        have hT1sub : T1 ⊆ K := Finset.mem_powerset.mp hT1
        have hT2sub : T2 ⊆ K := Finset.mem_powerset.mp hT2
        have h1 : a ∉ T1 := fun hmem => ha (hT1sub hmem)
        have h2 : a ∉ T2 := fun hmem => ha (hT2sub hmem)
        have h := congrArg (fun s : Finset α => s.erase a) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using h
      have hsum_image :
          ∑ T ∈ K.powerset.image (insert a), (-1 : R) ^ ((insert a K).card - T.card)
          = ∑ T ∈ K.powerset, (-1 : R) ^ ((insert a K).card - (insert a T).card) := by
        rw [Finset.sum_image hinj]
      rw [hsum_image]
      have hleft :
          ∑ T ∈ K.powerset, (-1 : R) ^ ((insert a K).card - T.card)
          = (-1 : R) * ∑ T ∈ K.powerset, (-1 : R) ^ (K.card - T.card) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro T hT
        have hTsub : T ⊆ K := Finset.mem_powerset.mp hT
        have hle : T.card ≤ K.card := Finset.card_le_card hTsub
        have hcard : (insert a K).card - T.card = (K.card - T.card) + 1 := by
          rw [Finset.card_insert_of_notMem ha]
          omega
        rw [hcard, pow_succ]
        ring
      have hright :
          ∑ T ∈ K.powerset, (-1 : R) ^ ((insert a K).card - (insert a T).card)
          = ∑ T ∈ K.powerset, (-1 : R) ^ (K.card - T.card) := by
        apply Finset.sum_congr rfl
        intro T hT
        have hTsub : T ⊆ K := Finset.mem_powerset.mp hT
        have hle : T.card ≤ K.card := Finset.card_le_card hTsub
        have hcard : (insert a K).card - (insert a T).card = K.card - T.card := by
          rw [Finset.card_insert_of_notMem ha,
            Finset.card_insert_of_notMem (fun hmem => ha (hTsub hmem))]
          omega
        rw [hcard]
      rw [hleft, hright]
      have hfinal :
          (-1 : R) * (∑ T ∈ K.powerset, (-1 : R) ^ (K.card - T.card))
            + ∑ T ∈ K.powerset, (-1 : R) ^ (K.card - T.card) = 0 := by ring
      rw [hfinal]
      have hne : insert a K ≠ ∅ := by
        intro h
        have hmem : a ∈ insert a K := Finset.mem_insert_self a K
        rw [h] at hmem
        exact Finset.notMem_empty a hmem
      simp [hne]

lemma inner_sum_eq_indicator {R : Type*} [CommRing R] {n : ℕ}
    (f : Fin n → Fin n) :
    ∑ S : Finset (Fin n),
        (if (Finset.univ.image f) ⊆ S then (-1 : R) ^ (n - S.card) else 0)
      = if Function.Surjective f then 1 else 0 := by
  classical
  let I : Finset (Fin n) := Finset.univ.image f
  let K : Finset (Fin n) := Finset.univ \ I
  have hsum_filter :
      ∑ S : Finset (Fin n), (if I ⊆ S then (-1 : R) ^ (n - S.card) else 0)
      = ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => I ⊆ S),
          (-1 : R) ^ (n - S.card) := by
    simp only [Finset.sum_filter]
  have hbij :
      ∑ T ∈ K.powerset, (-1 : R) ^ (K.card - T.card)
      = ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => I ⊆ S),
          (-1 : R) ^ (n - S.card) := by
    refine Finset.sum_bij'
      (fun T _ => I ∪ T) (fun S _ => S \ I) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.subset_union_left
    · intro S hS
      rw [Finset.mem_powerset]
      intro x hx
      rw [Finset.mem_sdiff] at hx
      rw [Finset.mem_sdiff]
      exact ⟨Finset.mem_univ x, hx.2⟩
    · intro T hT
      have hTsub : T ⊆ K := Finset.mem_powerset.mp hT
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hxI | hxT, hxI'⟩
        · exact (hxI' hxI).elim
        · exact hxT
      · intro hxT
        exact ⟨Or.inr hxT, (Finset.mem_sdiff.mp (hTsub hxT)).2⟩
    · intro S hS
      have hIS : I ⊆ S := (Finset.mem_filter.mp hS).2
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (hxI | ⟨hxS, _⟩)
        · exact hIS hxI
        · exact hxS
      · intro hxS
        by_cases hxI : x ∈ I
        · exact Or.inl hxI
        · exact Or.inr ⟨hxS, hxI⟩
    · intro T hT
      have hTsub : T ⊆ K := Finset.mem_powerset.mp hT
      have hTI : Disjoint I T := by
        rw [Finset.disjoint_left]
        intro x hxI hxT
        exact (Finset.mem_sdiff.mp (hTsub hxT)).2 hxI
      have hcard_union : (I ∪ T).card = I.card + T.card := Finset.card_union_of_disjoint hTI
      have hcard_K : K.card = n - I.card := by
        rw [show K = (Finset.univ : Finset (Fin n)) \ I from rfl,
          Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
      have hIle : I.card ≤ n := by
        have h := Finset.card_le_card (Finset.subset_univ I : I ⊆ (Finset.univ : Finset (Fin n)))
        simpa using h
      have hTle : T.card ≤ K.card := Finset.card_le_card hTsub
      have hcard : n - (I ∪ T).card = K.card - T.card := by
        rw [hcard_union, hcard_K]
        omega
      rw [hcard]
  have hsumS :
      ∑ S : Finset (Fin n), (if I ⊆ S then (-1 : R) ^ (n - S.card) else 0)
      = if K = ∅ then 1 else 0 := by
    rw [hsum_filter, ← hbij]
    exact sum_powerset_neg_one_pow K
  have hKsurj : K = ∅ ↔ Function.Surjective f := by
    dsimp [K]
    rw [Finset.sdiff_eq_empty_iff_subset]
    constructor
    · intro h y
      have hy : y ∈ I := h (Finset.mem_univ y)
      rw [Finset.mem_image] at hy
      obtain ⟨x, -, hx⟩ := hy
      exact ⟨x, hx⟩
    · intro h y _
      obtain ⟨x, hx⟩ := h y
      rw [Finset.mem_image]
      exact ⟨x, Finset.mem_univ x, hx⟩
  rw [hsumS]
  by_cases hK : K = ∅
  · have hs : Function.Surjective f := hKsurj.mp hK
    simp [hK, hs]
  · have hs : ¬ Function.Surjective f := fun hs => hK (hKsurj.mpr hs)
    simp [hK, hs]

theorem ryser_permanent_aux {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    A.permanent =
      ∑ S : Finset (Fin n),
        (-1 : R) ^ (n - S.card) * ∏ i : Fin n, ∑ j ∈ S, A i j := by
  classical
  have hperm : A.permanent = ∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i) := by
    rw [← Matrix.permanent_transpose (M := A)]
    rfl
  have hstep1 :
      ∑ S : Finset (Fin n), (-1 : R) ^ (n - S.card) * ∏ i : Fin n, ∑ j ∈ S, A i j
      = ∑ S : Finset (Fin n), (-1 : R) ^ (n - S.card) *
          ∑ f ∈ Fintype.piFinset (fun _ : Fin n => S), ∏ i, A i (f i) := by
    apply Finset.sum_congr rfl
    intro S _
    rw [← Finset.sum_prod_piFinset S A]
  have hstep2 :
      ∑ S : Finset (Fin n), (-1 : R) ^ (n - S.card) *
          ∑ f ∈ Fintype.piFinset (fun _ : Fin n => S), ∏ i, A i (f i)
      = ∑ S : Finset (Fin n), ∑ f : Fin n → Fin n,
          (-1 : R) ^ (n - S.card) *
            (if (∀ i, f i ∈ S) then ∏ i, A i (f i) else 0) := by
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.mul_sum]
    have hfilter2 : (Fintype.piFinset (fun _ : Fin n => S) : Finset (Fin n → Fin n))
        = (Finset.univ : Finset (Fin n → Fin n)).filter (fun f => ∀ i, f i ∈ S) := by
      ext f
      simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hfilter2, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f _
    by_cases hP : ∀ i, f i ∈ S <;> simp [hP]
  have hstep3 :
      ∑ S : Finset (Fin n), ∑ f : Fin n → Fin n,
          (-1 : R) ^ (n - S.card) *
            (if (∀ i, f i ∈ S) then ∏ i, A i (f i) else 0)
      = ∑ f : Fin n → Fin n, ∑ S : Finset (Fin n),
          (-1 : R) ^ (n - S.card) *
            (if (∀ i, f i ∈ S) then ∏ i, A i (f i) else 0) := by
    rw [Finset.sum_comm]
  have hstep4 :
      ∑ f : Fin n → Fin n, ∑ S : Finset (Fin n),
          (-1 : R) ^ (n - S.card) *
            (if (∀ i, f i ∈ S) then ∏ i, A i (f i) else 0)
      = ∑ f : Fin n → Fin n, (∏ i, A i (f i)) *
          (if Function.Surjective f then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro f _
    have hterm : ∀ S : Finset (Fin n),
        (-1 : R) ^ (n - S.card) * (if (∀ i, f i ∈ S) then ∏ i, A i (f i) else 0)
        = (∏ i, A i (f i)) * (if (∀ i, f i ∈ S) then (-1 : R) ^ (n - S.card) else 0) := by
      intro S
      by_cases hP : ∀ i, f i ∈ S
      · simp [hP]
        ring
      · simp [hP]
    have hrewrite :
        ∑ S : Finset (Fin n), (if (∀ i, f i ∈ S) then (-1 : R) ^ (n - S.card) else 0)
        = ∑ S : Finset (Fin n),
            (if (Finset.univ.image f) ⊆ S then (-1 : R) ^ (n - S.card) else 0) := by
      apply Finset.sum_congr rfl
      intro S _
      have hI : (Finset.univ.image f) ⊆ S ↔ ∀ i, f i ∈ S := by
        constructor
        · intro h i
          exact h (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
        · intro h x hx
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
          exact h i
      simp only [hI]
    rw [Finset.sum_congr rfl (fun S _ => hterm S), ← Finset.mul_sum]
    rw [hrewrite, inner_sum_eq_indicator f]
  have hstep5 :
      ∑ f : Fin n → Fin n, (∏ i, A i (f i)) *
          (if Function.Surjective f then 1 else 0)
      = ∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i) := by
    have hterm : ∀ f : Fin n → Fin n,
        (∏ i, A i (f i)) * (if Function.Surjective f then 1 else 0)
        = if Function.Bijective f then (∏ i, A i (f i)) else 0 := by
      intro f
      by_cases h : Function.Surjective f
      · have hinj : Function.Injective f :=
          (Finite.injective_iff_surjective (f := f)).mpr h
        have hb : Function.Bijective f := ⟨hinj, h⟩
        simp only [h, hb, ite_true, mul_one]
      · have hb : ¬ Function.Bijective f := fun hb => h hb.2
        simp only [h, hb, ite_false, mul_zero]
    calc
      ∑ f : Fin n → Fin n, (∏ i, A i (f i)) *
          (if Function.Surjective f then 1 else 0)
          = ∑ f : Fin n → Fin n,
              if Function.Bijective f then (∏ i, A i (f i)) else 0 := by
            apply Finset.sum_congr rfl
            intro f _
            exact hterm f
      _ = ∑ f ∈ (Finset.univ : Finset (Fin n → Fin n)).filter (fun f => Function.Bijective f),
              ∏ i, A i (f i) := by
            simp only [Finset.sum_filter]
      _ = ∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i) := by
            refine Finset.sum_bij'
              (fun f hf => Equiv.ofBijective f ((Finset.mem_filter.mp hf).2))
              (fun σ _ => (σ : Fin n → Fin n)) ?_ ?_ ?_ ?_ ?_
            · intro f hf
              exact Finset.mem_univ _
            · intro σ _
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩
            · intro f hf
              exact Equiv.coe_ofBijective f ((Finset.mem_filter.mp hf).2)
            · intro σ _
              exact Equiv.ofBijective_coe
            · intro f hf
              simp only [Equiv.coe_ofBijective]
  calc
    A.permanent = ∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i) := hperm
    _ = ∑ f : Fin n → Fin n, (∏ i, A i (f i)) *
          (if Function.Surjective f then 1 else 0) := hstep5.symm
    _ = ∑ f : Fin n → Fin n, ∑ S : Finset (Fin n),
          (-1 : R) ^ (n - S.card) *
            (if (∀ i, f i ∈ S) then ∏ i, A i (f i) else 0) := hstep4.symm
    _ = ∑ S : Finset (Fin n), ∑ f : Fin n → Fin n,
          (-1 : R) ^ (n - S.card) *
            (if (∀ i, f i ∈ S) then ∏ i, A i (f i) else 0) := hstep3.symm
    _ = ∑ S : Finset (Fin n), (-1 : R) ^ (n - S.card) *
          ∑ f ∈ Fintype.piFinset (fun _ : Fin n => S), ∏ i, A i (f i) := hstep2.symm
    _ = ∑ S : Finset (Fin n), (-1 : R) ^ (n - S.card) * ∏ i : Fin n, ∑ j ∈ S, A i j :=
          hstep1.symm

end RyserPermanent
