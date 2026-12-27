import Solution.Haynsworth.Congruence

open scoped Matrix Classical
open Matrix

namespace Haynsworth

variable {m n : ℕ}

lemma quadR_fromBlocks_combine (A : Matrix (Fin m) (Fin m) ℂ)
    (S : Matrix (Fin n) (Fin n) ℂ) (u : Fin m → ℂ) (v : Fin n → ℂ) :
    quadR (Matrix.fromBlocks A 0 0 S) (Sum.elim u v) = quadR A u + quadR S v := by
  unfold quadR
  rw [Matrix.fromBlocks_mulVec]
  simp [Function.star_sumElim, dotProduct, Fintype.sum_sum_type, Finset.sum_add_distrib,
    Complex.add_re]

noncomputable def combineMap (W₁ : Submodule ℂ (Fin m → ℂ))
    (W₂ : Submodule ℂ (Fin n → ℂ)) :
    (W₁ × W₂) →ₗ[ℂ] (Fin m ⊕ Fin n → ℂ) :=
  ((LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) ℂ ℂ).symm.toLinearMap).comp
    (LinearMap.prodMap W₁.subtype W₂.subtype)

lemma combineMap_apply (W₁ : Submodule ℂ (Fin m → ℂ))
    (W₂ : Submodule ℂ (Fin n → ℂ)) (u : W₁) (v : W₂) :
    combineMap W₁ W₂ (u, v) = Sum.elim u.1 v.1 := by
  funext i
  cases i <;> simp [combineMap]

lemma combineMap_injective (W₁ : Submodule ℂ (Fin m → ℂ))
    (W₂ : Submodule ℂ (Fin n → ℂ)) : Function.Injective (combineMap W₁ W₂) := by
  intro p q hpq
  obtain ⟨u, v⟩ := p
  obtain ⟨u', v'⟩ := q
  have h1 : Sum.elim u.1 v.1 = Sum.elim u'.1 v'.1 := by
    simpa [combineMap_apply] using hpq
  have hu : u = u' := by
    apply Subtype.ext
    funext i
    have := congrFun h1 (Sum.inl i)
    simpa using this
  have hv : v = v' := by
    apply Subtype.ext
    funext i
    have := congrFun h1 (Sum.inr i)
    simpa using this
  exact Prod.ext hu hv

lemma finrank_range_combineMap (W₁ : Submodule ℂ (Fin m → ℂ))
    (W₂ : Submodule ℂ (Fin n → ℂ)) :
    Module.finrank ℂ (LinearMap.range (combineMap W₁ W₂)) =
      Module.finrank ℂ W₁ + Module.finrank ℂ W₂ := by
  rw [LinearMap.finrank_range_of_inj (combineMap_injective W₁ W₂)]
  simp [Module.finrank_prod]

lemma posInertia_fromBlocks_add (A : Matrix (Fin m) (Fin m) ℂ)
    (S : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (hS : S.IsHermitian)
    (hM0 : (Matrix.fromBlocks A 0 0 S).IsHermitian) :
    posInertia (Matrix.fromBlocks A 0 0 S) hM0 =
      posInertia A hA + posInertia S hS := by
  apply le_antisymm
  · obtain ⟨ZA, hZA, hrankZA⟩ := exists_nonposSubspace_finrank hA
    obtain ⟨ZS, hZS, hrankZS⟩ := exists_nonposSubspace_finrank hS
    let Z : Submodule ℂ (Fin m ⊕ Fin n → ℂ) :=
      LinearMap.range (combineMap ZA ZS)
    have hZ : ∀ v ∈ Z, quadR (Matrix.fromBlocks A 0 0 S) v ≤ 0 := by
      intro v hv
      obtain ⟨p, rfl⟩ := hv
      obtain ⟨u, w⟩ := p
      rw [combineMap_apply, quadR_fromBlocks_combine]
      exact add_nonpos (hZA u.1 u.2) (hZS w.1 w.2)
    have hrankZ : Module.finrank ℂ Z =
        Fintype.card (Fin m ⊕ Fin n) - (posInertia A hA + posInertia S hS) := by
      change Module.finrank ℂ (LinearMap.range (combineMap ZA ZS)) = _
      rw [finrank_range_combineMap, hrankZA, hrankZS]
      simp only [Fintype.card_fin, Fintype.card_sum]
      have hA' := posInertia_le_card hA
      have hS' := posInertia_le_card hS
      simp only [Fintype.card_fin] at hA' hS'
      omega
    obtain ⟨W0, hW0, hrank0⟩ := exists_posSubspace_finrank hM0
    have hle := finrank_le_of_disjoint_nonpos hW0 hZ hrankZ
    simpa [hrank0] using hle
  · obtain ⟨WA, hWA, hrankWA⟩ := exists_posSubspace_finrank hA
    obtain ⟨WS, hWS, hrankWS⟩ := exists_posSubspace_finrank hS
    let W : Submodule ℂ (Fin m ⊕ Fin n → ℂ) :=
      LinearMap.range (combineMap WA WS)
    have hW : ∀ v ∈ W, v ≠ 0 → 0 < quadR (Matrix.fromBlocks A 0 0 S) v := by
      intro v hv hv0
      obtain ⟨p, rfl⟩ := hv
      obtain ⟨u, w⟩ := p
      have hq : quadR (Matrix.fromBlocks A 0 0 S) (Sum.elim u.1 w.1) =
          quadR A u.1 + quadR S w.1 := quadR_fromBlocks_combine A S u.1 w.1
      rw [← combineMap_apply WA WS u w] at hq
      rw [hq]
      have hpq0 : (u, w) ≠ 0 := by
        intro hzero
        apply hv0
        rw [← combineMap_apply WA WS u w, hzero]
        simp
      by_cases hu : u.1 = 0
      · have hw : w.1 ≠ 0 := by
          intro hw0
          apply hpq0
          exact Prod.ext (Subtype.ext hu) (Subtype.ext hw0)
        have hqA : quadR A u.1 = 0 := by rw [hu]; simp [quadR]
        rw [hqA, zero_add]
        exact hWS w.1 w.2 hw
      · by_cases hw : w.1 = 0
        · have hqS : quadR S w.1 = 0 := by rw [hw]; simp [quadR]
          rw [hqS, add_zero]
          exact hWA u.1 u.2 hu
        · have h1 := hWA u.1 u.2 hu
          have h2 := hWS w.1 w.2 hw
          linarith
    have hfin : Module.finrank ℂ W =
        posInertia A hA + posInertia S hS := by
      change Module.finrank ℂ (LinearMap.range (combineMap WA WS)) = _
      rw [finrank_range_combineMap, hrankWA, hrankWS]
    have hle := posInertia_bound_of_posDefSubspace hM0 hW
    rw [hfin] at hle
    exact hle

lemma negInertia_fromBlocks_add (A : Matrix (Fin m) (Fin m) ℂ)
    (S : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (hS : S.IsHermitian)
    (hM0 : (Matrix.fromBlocks A 0 0 S).IsHermitian) :
    negInertia (Matrix.fromBlocks A 0 0 S) hM0 =
      negInertia A hA + negInertia S hS := by
  apply le_antisymm
  · obtain ⟨ZA, hZA, hrankZA⟩ := exists_nonnegSubspace_finrank hA
    obtain ⟨ZS, hZS, hrankZS⟩ := exists_nonnegSubspace_finrank hS
    let Z : Submodule ℂ (Fin m ⊕ Fin n → ℂ) :=
      LinearMap.range (combineMap ZA ZS)
    have hZ : ∀ v ∈ Z, 0 ≤ quadR (Matrix.fromBlocks A 0 0 S) v := by
      intro v hv
      obtain ⟨p, rfl⟩ := hv
      obtain ⟨u, w⟩ := p
      rw [combineMap_apply, quadR_fromBlocks_combine]
      exact add_nonneg (hZA u.1 u.2) (hZS w.1 w.2)
    have hrankZ : Module.finrank ℂ Z =
        Fintype.card (Fin m ⊕ Fin n) - (negInertia A hA + negInertia S hS) := by
      change Module.finrank ℂ (LinearMap.range (combineMap ZA ZS)) = _
      rw [finrank_range_combineMap, hrankZA, hrankZS]
      simp only [Fintype.card_fin, Fintype.card_sum]
      have hA' := negInertia_le_card hA
      have hS' := negInertia_le_card hS
      simp only [Fintype.card_fin] at hA' hS'
      omega
    obtain ⟨W0, hW0, hrank0⟩ := exists_negSubspace_finrank hM0
    have hle := finrank_le_of_disjoint_nonneg hW0 hZ hrankZ
    simpa [hrank0] using hle
  · obtain ⟨WA, hWA, hrankWA⟩ := exists_negSubspace_finrank hA
    obtain ⟨WS, hWS, hrankWS⟩ := exists_negSubspace_finrank hS
    let W : Submodule ℂ (Fin m ⊕ Fin n → ℂ) :=
      LinearMap.range (combineMap WA WS)
    have hW : ∀ v ∈ W, v ≠ 0 → quadR (Matrix.fromBlocks A 0 0 S) v < 0 := by
      intro v hv hv0
      obtain ⟨p, rfl⟩ := hv
      obtain ⟨u, w⟩ := p
      have hq : quadR (Matrix.fromBlocks A 0 0 S) (Sum.elim u.1 w.1) =
          quadR A u.1 + quadR S w.1 := quadR_fromBlocks_combine A S u.1 w.1
      rw [← combineMap_apply WA WS u w] at hq
      rw [hq]
      have hpq0 : (u, w) ≠ 0 := by
        intro hzero
        apply hv0
        rw [← combineMap_apply WA WS u w, hzero]
        simp
      by_cases hu : u.1 = 0
      · have hw : w.1 ≠ 0 := by
          intro hw0
          apply hpq0
          exact Prod.ext (Subtype.ext hu) (Subtype.ext hw0)
        have hqA : quadR A u.1 = 0 := by rw [hu]; simp [quadR]
        rw [hqA, zero_add]
        exact hWS w.1 w.2 hw
      · by_cases hw : w.1 = 0
        · have hqS : quadR S w.1 = 0 := by rw [hw]; simp [quadR]
          rw [hqS, add_zero]
          exact hWA u.1 u.2 hu
        · have h1 := hWA u.1 u.2 hu
          have h2 := hWS w.1 w.2 hw
          linarith
    have hfin : Module.finrank ℂ W =
        negInertia A hA + negInertia S hS := by
      change Module.finrank ℂ (LinearMap.range (combineMap WA WS)) = _
      rw [finrank_range_combineMap, hrankWA, hrankWS]
    have hle := negInertia_bound_of_negDefSubspace hM0 hW
    rw [hfin] at hle
    exact hle

lemma zeroInertia_fromBlocks_add (A : Matrix (Fin m) (Fin m) ℂ)
    (S : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (hS : S.IsHermitian)
    (hM0 : (Matrix.fromBlocks A 0 0 S).IsHermitian) :
    zeroInertia (Matrix.fromBlocks A 0 0 S) hM0 =
      zeroInertia A hA + zeroInertia S hS := by
  have htot0 := inertia_total (Matrix.fromBlocks A 0 0 S) hM0
  have htotA := inertia_total A hA
  have htotS := inertia_total S hS
  have hpos := posInertia_fromBlocks_add A S hA hS hM0
  have hneg := negInertia_fromBlocks_add A S hA hS hM0
  have hcard : Fintype.card (Fin m ⊕ Fin n) =
      Fintype.card (Fin m) + Fintype.card (Fin n) := by simp
  omega

end Haynsworth
