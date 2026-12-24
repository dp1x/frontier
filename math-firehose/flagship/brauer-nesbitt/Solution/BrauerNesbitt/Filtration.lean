import Mathlib
import Solution.BrauerNesbitt.Basic

/-!
# Composition series existence and characteristic-polynomial multiplicativity

Note: `bnFactor` is assumed to be the `@[reducible]` definition in `Basic.lean`:
  `((c i.succ : Submodule A M) ⧸ (c i.castSucc).comap (c i.succ).subtype)`
(matching `Challenge.lean` verbatim).
-/

namespace BrauerNesbitt

open Polynomial

/-- Characteristic polynomial of a block upper-triangular matrix. -/
lemma charpoly_fromBlocks_zero₂₁' {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {R : Type*} [CommRing R]
    (M₁₁ : Matrix ι₁ ι₁ R) (M₁₂ : Matrix ι₁ ι₂ R) (M₂₂ : Matrix ι₂ ι₂ R) :
    (Matrix.fromBlocks M₁₁ M₁₂ 0 M₂₂).charpoly = M₁₁.charpoly * M₂₂.charpoly := by
  unfold Matrix.charpoly
  have h : Matrix.charmatrix (Matrix.fromBlocks M₁₁ M₁₂ 0 M₂₂) =
      Matrix.fromBlocks (Matrix.charmatrix M₁₁) (-M₁₂.map Polynomial.C) 0
        (Matrix.charmatrix M₂₂) := by
    ext (i | i) (j | j) <;>
      simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  rw [h, Matrix.det_fromBlocks_zero₂₁]

/-- Characteristic polynomial is invariant under linear equivalence. -/
lemma charpoly_eq_of_linearEquiv {k : Type*} [Field k]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module k M₁] [FiniteDimensional k M₁]
    [AddCommGroup M₂] [Module k M₂] [FiniteDimensional k M₂]
    (e : M₁ ≃ₗ[k] M₂) (f₁ : M₁ →ₗ[k] M₁) (f₂ : M₂ →ₗ[k] M₂)
    (hcomm : ∀ x, e (f₁ x) = f₂ (e x)) :
    f₁.charpoly = f₂.charpoly := by
  have heq : f₂ = e.conj f₁ := by
    ext y
    have := hcomm (e.symm y)
    simpa [LinearEquiv.conj_apply] using this.symm
  rw [heq, LinearEquiv.charpoly_conj]

/-- Characteristic polynomial of the identity endomorphism. -/
lemma charpoly_id_eq {k : Type*} [Field k]
    {M : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M] :
    (LinearMap.id : M →ₗ[k] M).charpoly = (X - 1 : Polynomial k) ^ Module.finrank k M := by
  let b := Module.finBasis k M
  rw [← LinearMap.charpoly_toMatrix (LinearMap.id : M →ₗ[k] M) b,
      LinearMap.toMatrix_id]
  unfold Matrix.charpoly
  rw [Matrix.charmatrix_one, Matrix.det_diagonal]
  simp [Finset.prod_const]

/-- Characteristic polynomial of the zero endomorphism. -/
lemma charpoly_zero_eq {k : Type*} [Field k]
    {M : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M] :
    (0 : M →ₗ[k] M).charpoly = (X : Polynomial k) ^ Module.finrank k M := by
  let b := Module.finBasis k M
  rw [← LinearMap.charpoly_toMatrix (0 : M →ₗ[k] M) b, map_zero]
  unfold Matrix.charpoly
  have h : Matrix.charmatrix (0 : Matrix (Fin (Module.finrank k M))
      (Fin (Module.finrank k M)) k) =
      Matrix.diagonal (fun _ => (X : Polynomial k)) := by
    ext i j
    simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply]
  rw [h, Matrix.det_diagonal]
  simp [Finset.prod_const]

/-- Short-exact multiplicativity of `charpoly` for an `A`-submodule `U ≤ M`. -/
lemma charpoly_shortExact {k : Type*} [Field k]
    {A : Type*} [Ring A] [Algebra k A]
    {M : Type*} [AddCommGroup M] [Module A M] [Module k M]
    [IsScalarTower k A M] [FiniteDimensional k M]
    (U : Submodule A M) (a : A) :
    (Algebra.lsmul k k M a).charpoly =
      (Algebra.lsmul k k U a).charpoly *
        (Algebra.lsmul k k (M ⧸ U) a).charpoly := by
  let f : M →ₗ[k] M := Algebra.lsmul k k M a
  let fU : U →ₗ[k] U := Algebra.lsmul k k U a
  let fQ : (M ⧸ U) →ₗ[k] (M ⧸ U) := Algebra.lsmul k k (M ⧸ U) a
  let Uk : Submodule k M := U.restrictScalars k
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl Uk
  let e : (Uk × W) ≃ₗ[k] M := Submodule.prodEquivOfIsCompl Uk W hUW
  have he_inl : ∀ u : Uk, e.symm (u : M) = (u, 0) := fun u =>
    e.symm_apply_eq.mpr (by simp [e, Submodule.coe_prodEquivOfIsCompl'])
  have he_inr : ∀ w : W, e.symm (w : M) = (0, w) := fun w =>
    e.symm_apply_eq.mpr (by simp [e, Submodule.coe_prodEquivOfIsCompl'])
  let qMap : W →ₗ[k] (M ⧸ U) := (U.mkQ.restrictScalars k).comp W.subtype
  have hq_inj : Function.Injective qMap := by
    intro w₁ w₂ h
    have hsub : qMap (w₁ - w₂) = 0 := by rw [map_sub, h, sub_self]
    have hmemU : ((w₁ - w₂ : W) : M) ∈ Uk := by
      change ((w₁ - w₂ : W) : M) ∈ U
      exact (Submodule.Quotient.mk_eq_zero U).mp hsub
    have hmemW : ((w₁ - w₂ : W) : M) ∈ W := (w₁ - w₂).2
    have hzero : ((w₁ - w₂ : W) : M) = 0 := by
      have : ((w₁ - w₂ : W) : M) ∈ Uk ⊓ W := ⟨hmemU, hmemW⟩
      rw [hUW.inf_eq_bot] at this
      exact this
    exact sub_eq_zero.mp (Subtype.ext hzero)
  have hq_surj : Function.Surjective qMap := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H m =>
      refine ⟨(e.symm m).2, ?_⟩
      have hm : m = ((e.symm m).1 : M) + ((e.symm m).2 : M) := by
        simpa [e, Submodule.coe_prodEquivOfIsCompl'] using (e.apply_symm_apply m).symm
      change U.mkQ ((e.symm m).2 : M) = U.mkQ m
      have hu : U.mkQ ((e.symm m).1 : M) = 0 :=
        (Submodule.Quotient.mk_eq_zero U).mpr (e.symm m).1.2
      calc
        U.mkQ ((e.symm m).2 : M) =
            U.mkQ ((e.symm m).1 : M) + U.mkQ ((e.symm m).2 : M) := by
              rw [hu, zero_add]
        _ = U.mkQ (((e.symm m).1 : M) + ((e.symm m).2 : M)) :=
          (map_add U.mkQ _ _).symm
        _ = U.mkQ m := congrArg U.mkQ hm.symm
  let qEquiv : W ≃ₗ[k] (M ⧸ U) := LinearEquiv.ofBijective qMap ⟨hq_inj, hq_surj⟩
  let bUk := Module.finBasis k Uk
  let bU : Module.Basis (Fin (Module.finrank k Uk)) k U := bUk
  let bW := Module.finBasis k W
  let bProd := bUk.prod bW
  let bM := bProd.map e
  let bQ := bW.map qEquiv
  let T := LinearMap.toMatrix bM bM f
  have h11 : ∀ i j, T (Sum.inl i) (Sum.inl j) = LinearMap.toMatrix bU bU fU i j := by
    intro i j
    simp only [T, LinearMap.toMatrix_apply, bM, Module.Basis.map_apply,
      Module.Basis.map_repr, LinearEquiv.trans_apply, bProd, Module.Basis.prod_apply,
      Module.Basis.prod_repr_inl]
    have hact : f (e (bUk j, 0)) = ((fU (bU j) : U) : M) := by
      have hb : (bUk j : M) = (bU j : M) := rfl
      simpa [e, Submodule.coe_prodEquivOfIsCompl', f, fU, Algebra.lsmul_coe, hb]
    have he_act : e.symm ((fU (bU j) : U) : M) = (fU (bU j), 0) :=
      he_inl (fU (bU j))
    change (bUk.repr (e.symm (f (e (bUk j, 0)))).1) i =
      (bU.repr (fU (bU j))) i
    rw [hact, he_act]
    rfl
  have h21 : ∀ i j, T (Sum.inr i) (Sum.inl j) = 0 := by
    intro i j
    simp only [T, LinearMap.toMatrix_apply, bM, Module.Basis.map_apply,
      Module.Basis.map_repr, LinearEquiv.trans_apply, bProd, Module.Basis.prod_apply,
      Module.Basis.prod_repr_inr]
    have hact : f (e (bUk j, 0)) = ((fU (bU j) : U) : M) := by
      have hb : (bUk j : M) = (bU j : M) := rfl
      simpa [e, Submodule.coe_prodEquivOfIsCompl', f, fU, Algebra.lsmul_coe, hb]
    have he_act : e.symm ((fU (bU j) : U) : M) = (fU (bU j), 0) :=
      he_inl (fU (bU j))
    change (bW.repr (e.symm (f (e (bUk j, 0)))).2) i = 0
    rw [hact, he_act, map_zero]
    rfl
  have h22 : ∀ i j, T (Sum.inr i) (Sum.inr j) = LinearMap.toMatrix bQ bQ fQ i j := by
    intro i j
    simp only [T, LinearMap.toMatrix_apply, bM, bQ, Module.Basis.map_apply,
      Module.Basis.map_repr, LinearEquiv.trans_apply, bProd, Module.Basis.prod_apply,
      Module.Basis.prod_repr_inr]
    simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]
    set p := e.symm (f (e (0, bW j)))
    have hp : f (e (0, bW j)) = (p.1 : M) + (p.2 : M) := by
      have hdecomp (z : M) :
          z = ((e.symm z).1 : M) + ((e.symm z).2 : M) := by
        simpa [e, Submodule.coe_prodEquivOfIsCompl'] using (e.apply_symm_apply z).symm
      simpa [p] using hdecomp (f (e (0, bW j)))
    have hfq : fQ (qEquiv (bW j)) = qEquiv p.2 := by
      change fQ (U.mkQ (bW j : M)) = U.mkQ (p.2 : M)
      have hcomm : fQ (U.mkQ (bW j : M)) = U.mkQ (f (bW j : M)) := by
        simp [fQ, f, Algebra.lsmul_coe]
      have he0 : e (0, bW j) = (bW j : M) := by
        simp [e, Submodule.coe_prodEquivOfIsCompl']
      have hp0 : U.mkQ (p.1 : M) = 0 :=
        (Submodule.Quotient.mk_eq_zero U).mpr p.1.2
      calc
        fQ (U.mkQ (bW j : M)) = U.mkQ (f (bW j : M)) := hcomm
        _ = U.mkQ (f (e (0, bW j))) := by rw [he0]
        _ = U.mkQ ((p.1 : M) + (p.2 : M)) := congrArg U.mkQ hp
        _ = U.mkQ (p.2 : M) := by rw [map_add, hp0, zero_add]
    change (bW.repr p.2) i =
      (bW.repr (qEquiv.symm (fQ (qEquiv (bW j))))) i
    rw [hfq, qEquiv.symm_apply_apply]
  have hT : T = Matrix.fromBlocks (LinearMap.toMatrix bU bU fU)
      (fun i j => T (Sum.inl i) (Sum.inr j)) 0
      (LinearMap.toMatrix bQ bQ fQ) := by
    ext (i | i) (j | j)
    · exact h11 i j
    · rfl
    · exact h21 i j
    · exact h22 i j
  rw [← LinearMap.charpoly_toMatrix f bM,
      ← LinearMap.charpoly_toMatrix fU bU,
      ← LinearMap.charpoly_toMatrix fQ bQ]
  change T.charpoly = (LinearMap.toMatrix bU bU fU).charpoly *
    (LinearMap.toMatrix bQ bQ fQ).charpoly
  rw [hT]
  exact charpoly_fromBlocks_zero₂₁' _ _ _

/-- Prefix product along a composition series starting at `⊥`. -/
lemma charpoly_compSeries_prefix {k : Type*} [Field k]
    {A : Type*} [Ring A] [Algebra k A]
    {M : Type*} [AddCommGroup M] [Module A M] [Module k M]
    [IsScalarTower k A M] [FiniteDimensional k M]
    (c : CompositionSeries (Submodule A M)) (hhead : c.head = ⊥) (a : A) :
    ∀ (m : ℕ) (hm : m ≤ c.length),
      (Algebra.lsmul k k (c ⟨m, Nat.lt_succ_of_le hm⟩) a).charpoly =
        ∏ i : Fin m, (Algebra.lsmul k k (bnFactor c ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) a).charpoly
  | 0, hm => by
    have hc0 : c ⟨0, Nat.lt_succ_of_le hm⟩ = ⊥ := hhead
    have hfr : Module.finrank k (c ⟨0, Nat.lt_succ_of_le hm⟩) = 0 := by
      rw [hc0]; exact finrank_bot k M
    have hsub : Subsingleton (c ⟨0, Nat.lt_succ_of_le hm⟩) := by
      rw [hc0]; infer_instance
    have hzero : Algebra.lsmul k k (c ⟨0, Nat.lt_succ_of_le hm⟩) a = 0 := by
      ext x
      exact congrArg Subtype.val (hsub.elim _ _)
    rw [hzero, charpoly_zero_eq, hfr, pow_zero, Fin.prod_univ_zero]
  | m + 1, hm => by
    let idxM : Fin (c.length + 1) := ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩
    let idxS : Fin (c.length + 1) := ⟨m + 1, Nat.lt_succ_of_le hm⟩
    let idxStep : Fin c.length := ⟨m, lt_of_lt_of_le (Nat.lt_succ_self m) hm⟩
    have hle : c idxM ≤ c idxS := (c.step idxStep).le
    let S := c idxS
    let T : Submodule A S := (c idxM).comap S.subtype
    rw [charpoly_shortExact (k := k) (A := A) T a]
    have eT : T ≃ₗ[A] c idxM := Submodule.comapSubtypeEquivOfLe hle
    have hT_cp : (Algebra.lsmul k k T a).charpoly = (Algebra.lsmul k k (c idxM) a).charpoly :=
      charpoly_eq_of_linearEquiv (eT.restrictScalars k) _ _ fun x => by
        simp [Algebra.lsmul_coe]
    rw [hT_cp, charpoly_compSeries_prefix c hhead a m (Nat.le_of_succ_le hm)]
    rw [Fin.prod_univ_castSucc]
    rfl

/-- Characteristic polynomial of `M` equals the product over the factors of any
    full composition series (`head = ⊥`, `last = ⊤`). -/
lemma charpoly_eq_prod_factors {k : Type*} [Field k]
    {A : Type*} [Ring A] [Algebra k A]
    {M : Type*} [AddCommGroup M] [Module A M] [Module k M]
    [IsScalarTower k A M] [FiniteDimensional k M]
    (c : CompositionSeries (Submodule A M)) (hhead : c.head = ⊥) (hlast : c.last = ⊤)
    (a : A) :
    (Algebra.lsmul k k M a).charpoly =
      ∏ i : Fin c.length, (Algebra.lsmul k k (bnFactor c i) a).charpoly := by
  have h := charpoly_compSeries_prefix (k := k) (A := A) (M := M) c hhead a
    c.length le_rfl
  have htop : c ⟨c.length, Nat.lt_succ_self c.length⟩ = ⊤ := hlast
  let eTop : (c ⟨c.length, Nat.lt_succ_self c.length⟩) ≃ₗ[k] M :=
    (LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv |>.restrictScalars k
  have hcp : (Algebra.lsmul k k M a).charpoly =
      (Algebra.lsmul k k (c ⟨c.length, Nat.lt_succ_self c.length⟩) a).charpoly := by
    symm
    exact charpoly_eq_of_linearEquiv eTop _ _ fun x => by
      simp [eTop, Algebra.lsmul_coe]
  rw [hcp, h]

set_option maxHeartbeats 800000 in
/-- Every finite-dimensional `A`-module has a full composition series
    (`head = ⊥`, `last = ⊤`). -/
lemma exists_full_compositionSeries {k : Type*} [Field k]
    {A : Type*} [Ring A] [Algebra k A]
    {M : Type*} [AddCommGroup M] [Module A M] [Module k M]
    [IsScalarTower k A M] [FiniteDimensional k M] :
    ∃ c : CompositionSeries (Submodule A M), c.head = ⊥ ∧ c.last = ⊤ := by
  suffices ∀ n : ℕ, ∀ (N : Type _) [AddCommGroup N] [Module A N] [Module k N]
      [IsScalarTower k A N] [FiniteDimensional k N],
      Module.finrank k N = n →
      ∃ c : CompositionSeries (Submodule A N), c.head = ⊥ ∧ c.last = ⊤ by
    exact this (Module.finrank k M) M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro N _ _ _ _ _ hn
    by_cases h0 : n = 0
    · subst h0
      have hsub : Subsingleton N := Module.finrank_zero_iff.mp hn
      refine ⟨{ length := 0
                toFun := fun _ => ⊥
                step := fun i => Fin.elim0 i }, rfl, ?_⟩
      change (⊥ : Submodule A N) = ⊤
      ext x
      simp [hsub.elim x 0]
    · have hpos : 0 < Module.finrank k N := by omega
      have hex : ∃ d : ℕ, ∃ U : Submodule A N, U ≠ ⊥ ∧ Module.finrank k U = d := by
        refine ⟨Module.finrank k N, ⊤, ?_, ?_⟩
        · intro htop
          have : Module.finrank k (⊤ : Submodule k N) = 0 := by
            have h' : (⊤ : Submodule k N) = ⊥ := by
              ext x; simpa using congrArg (x ∈ ·) htop
            rw [h', finrank_bot]
          rw [finrank_top] at this
          omega
        · exact finrank_top k N
      classical
      let d₀ := Nat.find hex
      obtain ⟨U, hUne, hUfr⟩ := Nat.find_spec hex
      have hUpos : 0 < Module.finrank k U := by
        by_contra hle
        have hz : Module.finrank k U = 0 := by omega
        have hsub : Subsingleton U := Module.finrank_zero_iff.mp hz
        apply hUne
        ext x
        simp only [Submodule.mem_bot]
        exact ⟨fun hx => congrArg Subtype.val (hsub.elim (⟨x, hx⟩ : U) 0),
               fun hx => hx ▸ U.zero_mem⟩
      have hUcov : (⊥ : Submodule A N) ⋖ U := by
        refine ⟨bot_lt_iff_ne_bot.mpr hUne, fun V hbotV hVU => ?_⟩
        have hVne : V ≠ ⊥ := ne_of_gt hbotV
        have hVle : Module.finrank k V ≤ Module.finrank k U :=
          Submodule.finrank_mono (show V.restrictScalars k ≤ U.restrictScalars k from hVU.le)
        have hVge : d₀ ≤ Module.finrank k V := Nat.find_min' hex ⟨V, hVne, rfl⟩
        have hVeq : Module.finrank k V = Module.finrank k U := by omega
        have hVU_k : V.restrictScalars k ≤ U.restrictScalars k := by
          intro x hx
          exact hVU.le hx
        have hVfin :
            Module.finrank k (V.restrictScalars k) = Module.finrank k V :=
          LinearEquiv.finrank_eq
            ((Submodule.restrictScalarsEquiv (S := k) (R := A) (M := N) V).restrictScalars k)
        have hUfin :
            Module.finrank k (U.restrictScalars k) = Module.finrank k U :=
          LinearEquiv.finrank_eq
            ((Submodule.restrictScalarsEquiv (S := k) (R := A) (M := N) U).restrictScalars k)
        have hVeq_k : Module.finrank k (V.restrictScalars k) =
            Module.finrank k (U.restrictScalars k) := by
          calc
            Module.finrank k (V.restrictScalars k) = Module.finrank k V := hVfin
            _ = Module.finrank k U := hVeq
            _ = Module.finrank k (U.restrictScalars k) := hUfin.symm
        have hEqk : V.restrictScalars k = U.restrictScalars k := by
          apply Submodule.eq_of_le_of_finrank_eq
          · exact hVU_k
          · exact hVeq_k
        have hVUeq : V = U := by
          ext x
          simpa only [Submodule.restrictScalars_mem] using (SetLike.ext_iff.mp hEqk x)
        exact hVU.ne hVUeq
      have hqlt : Module.finrank k (N ⧸ U) < n := by
        have hadd := Submodule.finrank_quotient_add_finrank (U.restrictScalars k)
        change Module.finrank k (N ⧸ U) + Module.finrank k U = Module.finrank k N at hadd
        omega
      obtain ⟨c', hc'h, hc'l⟩ := ih _ hqlt (N ⧸ U) rfl
      let c : CompositionSeries (Submodule A N) :=
        { length := c'.length + 1
          toFun := Fin.cases ⊥ (fun j => (c' j).comap U.mkQ)
          step := fun i => by
            refine Fin.cases ?_ ?_ i
            · change (⊥ : Submodule A N) ⋖ (c' 0).comap U.mkQ
              have h0' : c' 0 = ⊥ := hc'h
              rw [h0', Submodule.comap_bot, Submodule.ker_mkQ]
              exact hUcov
            · intro j
              change (c' j.castSucc).comap U.mkQ ⋖ (c' j.succ).comap U.mkQ
              have hst : c' j.castSucc ⋖ c' j.succ := c'.step j
              have hle' : (c' j.castSucc).comap U.mkQ ≤ (c' j.succ).comap U.mkQ :=
                Submodule.comap_mono hst.le
              refine ⟨lt_of_le_of_ne hle' ?_, fun W h1 h2 => ?_⟩
              · intro heq
                have := congrArg (Submodule.map U.mkQ) heq
                simp only [Submodule.map_comap_eq_of_surjective U.mkQ_surjective] at this
                exact hst.ne this
              · have hUle : U ≤ W := by
                  calc U = (⊥ : Submodule A (N ⧸ U)).comap U.mkQ := by
                          rw [Submodule.comap_bot, Submodule.ker_mkQ]
                    _ ≤ (c' j.castSucc).comap U.mkQ := Submodule.comap_mono bot_le
                    _ ≤ W := h1.le
                have hWmap1 : c' j.castSucc < W.map U.mkQ := by
                  refine lt_of_le_of_ne ?_ ?_
                  · have := Submodule.map_mono (f := U.mkQ) h1.le
                    rwa [Submodule.map_comap_eq_of_surjective U.mkQ_surjective] at this
                  · intro heq
                    have := congrArg (Submodule.comap U.mkQ) heq
                    rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hUle] at this
                    exact h1.ne this
                have hWmap2 : W.map U.mkQ < c' j.succ := by
                  refine lt_of_le_of_ne ?_ ?_
                  · have := Submodule.map_mono (f := U.mkQ) h2.le
                    rwa [Submodule.map_comap_eq_of_surjective U.mkQ_surjective] at this
                  · intro heq
                    have := congrArg (Submodule.comap U.mkQ) heq
                    rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hUle] at this
                    exact h2.ne this
                exact hst.2 hWmap1 hWmap2 }
      refine ⟨c, rfl, ?_⟩
      change (c' (Fin.last c'.length)).comap U.mkQ = ⊤
      change c'.last.comap U.mkQ = ⊤
      rw [hc'l, Submodule.comap_top]

end BrauerNesbitt
