import Mathlib

open Polynomial

/-- The `i`-th composition factor of a composition series of `A`-submodules of `M`,
as an `A`-module: the successive quotient `s(i+1) / s(i)`.
(Identical copy of the definition in `Challenge.lean`.) -/
@[reducible] def bnFactor {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    (s : CompositionSeries (Submodule A M)) (i : Fin s.length) :=
  (s.toFun i.succ : Submodule A M) ⧸ (s.toFun i.castSucc).comap (s.toFun i.succ).subtype

namespace BrauerNesbitt

section Instances

variable {k A M : Type*} [Field k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]

/-- An `A`-submodule of a finite-dimensional `k`-space is finite-dimensional over `k`. -/
instance finite_submodule_over_k [FiniteDimensional k M] (U : Submodule A M) :
    Module.Finite k U :=
  Module.Finite.equiv
    { toFun := fun x : U.restrictScalars k => ⟨x.1, x.2⟩
      invFun := fun x : U => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- A quotient by an `A`-submodule of a finite-dimensional `k`-space is finite-dimensional over `k`. -/
instance finite_quotient_over_k [FiniteDimensional k M] (U : Submodule A M) :
    Module.Finite k (M ⧸ U) :=
  Module.Finite.of_surjective (U.mkQ.restrictScalars k) (Submodule.mkQ_surjective U)

end Instances

section Filtration

variable {k A M : Type*} [Field k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
  [FiniteDimensional k M]

/-- Every finite-dimensional `A`-module has a composition series from `⊥` to `⊤`. -/
theorem exists_compositionSeries (k : Type*) [Field k] [Algebra k A]
    [Module k M] [IsScalarTower k A M] [FiniteDimensional k M] :
    ∃ s : CompositionSeries (Submodule A M), s.head = ⊥ ∧ s.last = ⊤ := by
  have : IsNoetherian A M := isNoetherian_of_tower k inferInstance
  have : IsArtinian A M := isArtinian_of_tower k inferInstance
  exact exists_compositionSeries_of_isNoetherian_isArtinian A M

/-- Composition factors of a composition series are simple `A`-modules. -/
theorem isSimpleModule_bnFactor (s : CompositionSeries (Submodule A M)) (i : Fin s.length) :
    IsSimpleModule A (bnFactor s i) :=
  (covBy_iff_quot_is_simple (s.step i).le).mp (s.step i)

/-- Characteristic polynomials of `Algebra.lsmul` are invariant under `A`-linear isomorphism. -/
theorem charpoly_lsmul_congr {S T : Type*} [AddCommGroup S] [Module A S] [Module k S]
    [IsScalarTower k A S] [FiniteDimensional k S]
    [AddCommGroup T] [Module A T] [Module k T] [IsScalarTower k A T]
    [FiniteDimensional k T]
    (e : S ≃ₗ[A] T) (a : A) :
    (Algebra.lsmul k k S a).charpoly = (Algebra.lsmul k k T a).charpoly := by
  have hconj : (e.restrictScalars k).conj (Algebra.lsmul k k S a)
      = Algebra.lsmul k k T a := by
    ext t
    simp [LinearEquiv.conj_apply, Algebra.lsmul_apply, e.symm.map_smul]
  rw [← hconj, LinearEquiv.charpoly_conj]

/-- Characteristic polynomial of `lsmul a` on a subsingleton module is `1`. -/
theorem charpoly_lsmul_of_subsingleton {S : Type*} [AddCommGroup S] [Module A S] [Module k S]
    [IsScalarTower k A S] [FiniteDimensional k S] [Subsingleton S] (a : A) :
    (Algebra.lsmul k k S a).charpoly = 1 := by
  have hb : Module.finrank k S = 0 := Module.finrank_zero_of_subsingleton
  let b : Module.Basis (Fin 0) k S := Module.finBasisOfFinrankEq k S hb
  rw [← LinearMap.charpoly_toMatrix _ b, Matrix.charpoly_isEmpty]

/-- Characteristic polynomial of `Algebra.lsmul k k S a` when `a` acts as the identity. -/
theorem charpoly_lsmul_eq_id {S : Type*} [AddCommGroup S] [Module A S] [Module k S]
    [IsScalarTower k A S] [FiniteDimensional k S] {a : A}
    (ha : ∀ s : S, a • s = s) :
    (Algebra.lsmul k k S a).charpoly = (X - 1 : Polynomial k) ^ Module.finrank k S := by
  have hid : Algebra.lsmul k k S a = LinearMap.id := by
    ext s
    exact ha s
  let b := Module.finBasis k S
  rw [hid, ← LinearMap.charpoly_toMatrix _ b, LinearMap.toMatrix_id, Matrix.charpoly_one,
    Fintype.card_fin]

/-- Characteristic polynomial of `Algebra.lsmul k k S a` when `a` acts as zero. -/
theorem charpoly_lsmul_eq_zero {S : Type*} [AddCommGroup S] [Module A S] [Module k S]
    [IsScalarTower k A S] [FiniteDimensional k S] {a : A}
    (ha : ∀ s : S, a • s = 0) :
    (Algebra.lsmul k k S a).charpoly = (X : Polynomial k) ^ Module.finrank k S := by
  have hz : Algebra.lsmul k k S a = 0 := by
    ext s
    exact ha s
  let b := Module.finBasis k S
  rw [hz, ← LinearMap.charpoly_toMatrix _ b, map_zero, Matrix.charpoly_zero, Fintype.card_fin]

/-- Multiplicativity of characteristic polynomials in a short exact sequence
`U ↪ M ↠ M ⧸ U` for the action of `a : A`. -/
theorem charpoly_shortExact (U : Submodule A M) (a : A) :
    (Algebra.lsmul k k M a).charpoly
      = (Algebra.lsmul k k U a).charpoly * (Algebra.lsmul k k (M ⧸ U) a).charpoly := by
  sorry

/-- Product formula for the characteristic polynomial on `s.last` along a composition
series `s` starting at `⊥`. -/
theorem charpoly_last_eq_prod (a : A) :
    ∀ (n : ℕ) (s : CompositionSeries (Submodule A M)), s.length = n → s.head = ⊥ →
      (Algebra.lsmul k k s.last a).charpoly
        = ∏ i : Fin s.length, (Algebra.lsmul k k (bnFactor s i) a).charpoly
  | 0, s, hn, hs0 => by
    have hbot : s.last = ⊥ := by
      change s.toFun (Fin.last s.length) = ⊥
      have hidx : Fin.last s.length = (0 : Fin (s.length + 1)) := Fin.ext (by simp [hn])
      rw [hidx]
      exact hs0
    have : Subsingleton s.last := by
      rw [hbot]
      infer_instance
    rw [charpoly_lsmul_of_subsingleton a]
    symm
    apply Finset.prod_eq_one
    intro i _
    exact Fin.elim0 (hn ▸ i)
  | m + 1, s, hn, hs0 => by
    have hpos : 0 < s.length := by omega
    let s' := s.eraseLast
    have hs'_len : s'.length = m := by
      change s.length - 1 = m
      omega
    have hs'_head : s'.head = ⊥ := by
      change s.toFun ⟨0, by omega⟩ = ⊥
      exact hs0
    have ih := charpoly_last_eq_prod a m s' hs'_len hs'_head
    have hle : s'.last ≤ s.last := CompositionSeries.last_eraseLast_le s
    let U : Submodule A s.last := s'.last.comap s.last.subtype
    rw [charpoly_shortExact U a]
    let eU : U ≃ₗ[A] s'.last :=
      (U.equivMapOfInjective s.last.subtype (Submodule.injective_subtype _)).trans
        (LinearEquiv.ofEq _ _ (by rw [Submodule.map_comap_subtype, inf_eq_right.mpr hle]))
    rw [charpoly_lsmul_congr eU a, ih]
    let lastIdx : Fin s.length := ⟨m, by omega⟩
    have hlast_succ : s.toFun lastIdx.succ = s.last :=
      congrArg s.toFun (Fin.ext (by simp [lastIdx, hn]))
    have hlast_cast : s.toFun lastIdx.castSucc = s'.last := by
      change s.toFun ⟨m, by omega⟩ = s.toFun ⟨s.length - 1, by omega⟩
      exact congrArg s.toFun (Fin.ext (by change m = s.length - 1; omega))
    let eLast : (s.last ⧸ U) ≃ₗ[A] bnFactor s lastIdx :=
      Submodule.Quotient.equiv U _ (LinearEquiv.ofEq _ _ hlast_succ.symm) <| by
        ext x
        simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_coe, U]
        constructor
        · rintro ⟨y, hy, rfl⟩
          change (y : M) ∈ s.toFun lastIdx.castSucc
          rw [hlast_cast]
          exact hy
        · intro hx
          refine ⟨⟨x.1, by rw [← hlast_succ]; exact x.2⟩, ?_, rfl⟩
          change x.1 ∈ s'.last
          rw [← hlast_cast]
          exact hx
    rw [charpoly_lsmul_congr eLast a]
    let eFin : Fin (m + 1) ≃ Fin s.length := finCongr hn.symm
    let eFin' : Fin m ≃ Fin s'.length := finCongr hs'_len.symm
    rw [← Equiv.prod_comp eFin, Fin.prod_univ_castSucc]
    congr 1
    · rw [← Equiv.prod_comp eFin']
      apply Finset.prod_congr rfl
      intro i _
      let j1 : Fin s'.length := eFin' i
      let j2 : Fin s.length := eFin i.castSucc
      have hs_succ : s'.toFun j1.succ = s.toFun j2.succ := by
        change s.toFun ⟨i.1 + 1, by omega⟩ = s.toFun ⟨i.1 + 1, by omega⟩
        rfl
      have hs_cast : s'.toFun j1.castSucc = s.toFun j2.castSucc := by
        change s.toFun ⟨i.1, by omega⟩ = s.toFun ⟨i.1, by omega⟩
        rfl
      let eFac : bnFactor s' j1 ≃ₗ[A] bnFactor s j2 :=
        Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hs_succ) <| by
          ext x
          simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_coe]
          constructor
          · rintro ⟨y, hy, rfl⟩
            change (y : M) ∈ s.toFun j2.castSucc
            rw [← hs_cast]
            exact hy
          · intro hx
            refine ⟨⟨x.1, by rw [hs_succ]; exact x.2⟩, ?_, rfl⟩
            change x.1 ∈ s'.toFun j1.castSucc
            rw [hs_cast]
            exact hx
      exact charpoly_lsmul_congr eFac a

/-- Product formula over a composition series from `⊥` to `⊤`. -/
theorem charpoly_eq_prod (a : A) (s : CompositionSeries (Submodule A M))
    (hs0 : s.head = ⊥) (hs1 : s.last = ⊤) :
    (Algebra.lsmul k k M a).charpoly
      = ∏ i : Fin s.length, (Algebra.lsmul k k (bnFactor s i) a).charpoly := by
  rw [← charpoly_last_eq_prod a s.length s rfl hs0]
  let eTop : s.last ≃ₗ[A] M := (LinearEquiv.ofEq _ _ hs1).trans Submodule.topEquiv
  exact (charpoly_lsmul_congr eTop a).symm

end Filtration

end BrauerNesbitt
