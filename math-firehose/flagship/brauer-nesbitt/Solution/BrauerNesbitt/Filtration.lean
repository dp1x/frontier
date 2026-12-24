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
  let Uk : Submodule k M := U.restrictScalars k
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl Uk
  let e : (Uk × W) ≃ₗ[k] M := Submodule.prodEquivOfIsCompl Uk W hUW
  let eU : Uk ≃ₗ[k] U :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let qId : (M ⧸ U) ≃ₗ[k] (M ⧸ Uk) :=
    { toFun := Quotient.lift (fun m => Uk.mkQ m) fun x y hxy => by
        change Uk.mkQ x = Uk.mkQ y
        rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact (QuotientAddGroup.leftRel_apply.mp hxy : -x + y ∈ U) |> fun h => by
          simpa [sub_eq_add_neg, add_comm] using Uk.neg_mem h
      invFun := Quotient.lift (fun m => U.mkQ m) fun x y hxy => by
        change U.mkQ x = U.mkQ y
        rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact (QuotientAddGroup.leftRel_apply.mp hxy : -x + y ∈ Uk) |> fun h => by
          simpa [sub_eq_add_neg, add_comm] using U.neg_mem h
      left_inv := fun x => Quotient.inductionOn x fun _ => rfl
      right_inv := fun x => Quotient.inductionOn x fun _ => rfl
      map_add' := fun x y => Quotient.inductionOn₂ x y fun _ _ => rfl
      map_smul' := fun c x => Quotient.inductionOn x fun _ => rfl }
  let eQ : (M ⧸ Uk) ≃ₗ[k] W := Uk.quotientEquivOfIsCompl W hUW
  let eQ' : (M ⧸ U) ≃ₗ[k] W := qId.trans eQ
  have he_snd : ∀ m : M, (e.symm m).2 = eQ' (U.mkQ m) := by
    intro m
    have hm : ((e.symm m).1 : M) + ((e.symm m).2 : M) = m := by
      simpa [e, Submodule.coe_prodEquivOfIsCompl'] using e.apply_symm_apply m
    change (e.symm m).2 = eQ (Uk.mkQ m)
    have hq : Uk.mkQ m = Uk.mkQ ((e.symm m).1 : M) + Uk.mkQ ((e.symm m).2 : M) := by
      rw [← map_add, hm]
    rw [hq]
    have hzero : Uk.mkQ ((e.symm m).1 : M) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact (e.symm m).1.2
    rw [hzero, zero_add, Submodule.mkQ_apply]
    exact (Submodule.quotientEquivOfIsCompl_apply_mk_right hUW (e.symm m).2).symm
  let bU := Module.finBasis k Uk
  let bW := Module.finBasis k W
  let b := (bU.prod bW).map e
  let f := Algebra.lsmul k k M a
  let mat := LinearMap.toMatrix b b f
  have h21 : mat.toBlocks₂₁ = 0 := by
    ext i j
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply, mat,
      LinearMap.toMatrix_apply, b, Module.Basis.map_apply, Module.Basis.map_repr,
      LinearEquiv.trans_apply, Module.Basis.prod_apply, LinearEquiv.symm_apply_apply,
      Module.Basis.prod_repr_inr]
    have hmem : f (e (bU j, 0)) ∈ Uk := by
      have : e (bU j, 0) = (bU j : M) := by simp [e, Submodule.coe_prodEquivOfIsCompl']
      rw [this]
      exact U.smul_mem a (bU j).2
    have hsym : (e.symm (f (e (bU j, 0)))).2 = 0 := by
      exact Iff.mpr (Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero Uk W hUW) hmem
    exact (congrArg (fun x => bW.repr x i) hsym).trans (by simp [map_zero])
  have h11 : mat.toBlocks₁₁ = LinearMap.toMatrix bU bU (eU.symm.conj (Algebra.lsmul k k U a)) := by
    ext i j
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply, mat,
      LinearMap.toMatrix_apply, b, Module.Basis.map_apply, Module.Basis.map_repr,
      LinearEquiv.trans_apply, Module.Basis.prod_apply, LinearEquiv.symm_apply_apply,
      Module.Basis.prod_repr_inl]
    congr 2
    have hmem : a • (bU j : M) ∈ Uk := U.smul_mem a (bU j).2
    have he1 : e (bU j, 0) = (bU j : M) := by simp [e, Submodule.coe_prodEquivOfIsCompl']
    have hfe : f (e (bU j, 0)) = ((⟨a • (bU j : M), hmem⟩ : Uk) : M) := by
      simp [f, Algebra.lsmul_apply, he1]
    have hsym1 : (e.symm (f (e (bU j, 0)))).1 = ⟨a • (bU j : M), hmem⟩ := by
      rw [congrArg e.symm hfe]
      simp [Submodule.prodEquivOfIsCompl_symm_apply_left Uk W hUW]
      rfl
    have heq : eU.symm (Algebra.lsmul k k U a (eU (bU j))) = ⟨a • (bU j : M), hmem⟩ := by
      simp [eU, Algebra.lsmul_apply]
    exact hsym1.trans heq.symm
  have h22 : mat.toBlocks₂₂ = LinearMap.toMatrix bW bW (eQ'.conj (Algebra.lsmul k k (M ⧸ U) a)) := by
    ext i j
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, mat,
      LinearMap.toMatrix_apply, b, Module.Basis.map_apply, Module.Basis.map_repr,
      LinearEquiv.trans_apply, Module.Basis.prod_apply, LinearEquiv.symm_apply_apply,
      Module.Basis.prod_repr_inr]
    congr 2
    have he2 : e (0, bW j) = (bW j : M) := by simp [e, Submodule.coe_prodEquivOfIsCompl']
    have hfe2 : (e.symm (f (e (0, bW j)))).2 = eQ' (U.mkQ (f (e (0, bW j)))) := he_snd _
    have hsym : eQ'.symm (bW j) = U.mkQ (bW j : M) := rfl
    have heq2 : eQ' (U.mkQ (f (e (0, bW j)))) = eQ' (Algebra.lsmul k k (M ⧸ U) a (eQ'.symm (bW j))) := by
      rw [hsym]
      simp [f, Algebra.lsmul_apply, he2, map_smul, eQ']
      rfl
    exact hfe2.trans heq2
  rw [← LinearMap.charpoly_toMatrix f b]
  change mat.charpoly = _
  rw [← Matrix.fromBlocks_toBlocks mat, h21, Matrix.charpoly_fromBlocks_zero₂₁, h11, h22,
    LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix,
    LinearEquiv.charpoly_conj, LinearEquiv.charpoly_conj]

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
