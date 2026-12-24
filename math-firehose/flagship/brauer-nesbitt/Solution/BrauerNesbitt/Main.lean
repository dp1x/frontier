import Mathlib
import Solution.BrauerNesbitt.Filtration
import Solution.BrauerNesbitt.Semisimple

open Polynomial

/-- **BrauerΓÇôNesbitt theorem** (charpoly form, universe-clean). See `Challenge.lean`. -/
theorem brauer_nesbitt_charpoly
    {k : Type*} [Field k]
    {A : Type*} [Ring A] [Algebra k A] [FiniteDimensional k A]
    {M N : Type*} [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
      [FiniteDimensional k M]
    [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N]
      [FiniteDimensional k N]
    (hChar : ΓêÇ a : A,
      (Algebra.lsmul k k M a).charpoly = (Algebra.lsmul k k N a).charpoly) :
    Γêâ (cM : CompositionSeries (Submodule A M)) (cN : CompositionSeries (Submodule A N))
      (hLen : cM.length = cN.length) (╧â : Equiv.Perm (Fin cM.length)),
      ΓêÇ i : Fin cM.length,
        Nonempty (bnFactor cM i ΓëâΓéù[A] bnFactor cN (hLen Γû╕ ╧â i)) := by
  classical
  obtain Γƒ¿cM, hcM0, hcM1Γƒ⌐ := BrauerNesbitt.exists_compositionSeries (k := k) (A := A) (M := M)
  obtain Γƒ¿cN, hcN0, hcN1Γƒ⌐ := BrauerNesbitt.exists_compositionSeries (k := k) (A := A) (M := N)
  obtain Γƒ¿n, e, bM, bN, hbM, hbN, hsameM, hsameN, hsameMNΓƒ⌐ :=
    BrauerNesbitt.exists_block_idempotents_for_series (k := k) cM cN
  haveI hsimpleM : ΓêÇ i : Fin cM.length, IsSimpleModule A (bnFactor cM i) :=
    BrauerNesbitt.isSimpleModule_bnFactor cM
  haveI hsimpleN : ΓêÇ j : Fin cN.length, IsSimpleModule A (bnFactor cN j) :=
    BrauerNesbitt.isSimpleModule_bnFactor cN
  have hrm_id : ΓêÇ r : Γäò, Polynomial.rootMultiplicity (1 : k) ((X - 1 : Polynomial k) ^ r) = r := by
    intro r
    rw [ΓåÉ Polynomial.C_1, Polynomial.rootMultiplicity_X_sub_C_pow]
  have hrm_zero : ΓêÇ r : Γäò, Polynomial.rootMultiplicity (1 : k) ((X : Polynomial k) ^ r) = 0 := by
    intro r
    apply Polynomial.rootMultiplicity_eq_zero
    simp [Polynomial.eval_pow]
  -- Compute `rootMultiplicity 1` of `charpoly (e b)` on any module with block assignment.
  -- Every block `b` has equal multiplicity in `cM` and `cN`.
  have hcard : ΓêÇ b : Fin n,
      Fintype.card {i : Fin cM.length // bM i = b} =
      Fintype.card {j : Fin cN.length // bN j = b} := by
    intro b
    have heq : (Γêæ i : Fin cM.length, if bM i = b then Module.finrank k (bnFactor cM i) else 0)
        = (Γêæ j : Fin cN.length, if bN j = b then Module.finrank k (bnFactor cN j) else 0) := by
      have hrmM : Polynomial.rootMultiplicity (1 : k) (Algebra.lsmul k k M (e b)).charpoly
          = Γêæ i : Fin cM.length, if bM i = b then Module.finrank k (bnFactor cM i) else 0 := by
        rw [BrauerNesbitt.charpoly_eq_prod (e b) cM hcM0 hcM1]
        have hprod_ne : (ΓêÅ i : Fin cM.length, (Algebra.lsmul k k (bnFactor cM i) (e b)).charpoly) Γëá 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => (LinearMap.charpoly_monic _).ne_zero
        have hrm : Polynomial.rootMultiplicity (1 : k) (ΓêÅ i : Fin cM.length, (Algebra.lsmul k k (bnFactor cM i) (e b)).charpoly)
            = Γêæ i : Fin cM.length, Polynomial.rootMultiplicity (1 : k) (Algebra.lsmul k k (bnFactor cM i) (e b)).charpoly := by
          have hrm_prod : ΓêÇ {n : Γäò} (f : Fin n ΓåÆ Polynomial k), (ΓêÅ i, f i) Γëá 0 ΓåÆ
              Polynomial.rootMultiplicity (1 : k) (ΓêÅ i, f i) = Γêæ i, Polynomial.rootMultiplicity (1 : k) (f i) := by
            intro n f hne
            induction n with
            | zero => simp
            | succ n ih =>
              rw [Fin.prod_univ_succ]
              have hne' : (ΓêÅ i : Fin n, f (Fin.succ i)) Γëá 0 := by
                apply Finset.prod_ne_zero_iff.mpr
                intro i _
                exact (Finset.prod_ne_zero_iff.mp hne) (Fin.succ i) (Finset.mem_univ _)
              rw [Polynomial.rootMultiplicity_mul hne]
              congr 1
              exact ih (fun i => f (Fin.succ i)) hne'
          exact hrm_prod (fun i => (Algebra.lsmul k k (bnFactor cM i) (e b)).charpoly) hprod_ne
        rw [hrm]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : bM i = b
        ┬╖ rw [if_pos h, BrauerNesbitt.charpoly_lsmul_eq_id ((hbM i b).1 h.symm), hrm_id]
        ┬╖ rw [if_neg h, BrauerNesbitt.charpoly_lsmul_eq_zero ((hbM i b).2 (Ne.symm h)), hrm_zero]
      have hrmN : Polynomial.rootMultiplicity (1 : k) (Algebra.lsmul k k N (e b)).charpoly
          = Γêæ j : Fin cN.length, if bN j = b then Module.finrank k (bnFactor cN j) else 0 := by
        rw [BrauerNesbitt.charpoly_eq_prod (e b) cN hcN0 hcN1]
        have hprod_ne : (ΓêÅ j : Fin cN.length, (Algebra.lsmul k k (bnFactor cN j) (e b)).charpoly) Γëá 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ => (LinearMap.charpoly_monic _).ne_zero
        have hrm : Polynomial.rootMultiplicity (1 : k) (ΓêÅ j : Fin cN.length, (Algebra.lsmul k k (bnFactor cN j) (e b)).charpoly)
            = Γêæ j : Fin cN.length, Polynomial.rootMultiplicity (1 : k) (Algebra.lsmul k k (bnFactor cN j) (e b)).charpoly := by
          induction cN.length with
          | zero => simp
          | succ n ih =>
            rw [Fin.prod_univ_succ]
            have hne : (ΓêÅ j : Fin n, (Algebra.lsmul k k (bnFactor cN (Fin.succ j)) (e b)).charpoly) Γëá 0 := by
              apply Finset.prod_ne_zero_iff.mpr
              intro j _
              exact (LinearMap.charpoly_monic _).ne_zero
            rw [Polynomial.rootMultiplicity_mul hprod_ne]
            congr 1
            exact ih (fun j => (Algebra.lsmul k k (bnFactor cN (Fin.succ j)) (e b)).charpoly) hne
        rw [hrm]
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : bN j = b
        ┬╖ rw [if_pos h, BrauerNesbitt.charpoly_lsmul_eq_id ((hbN j b).1 h.symm), hrm_id]
        ┬╖ rw [if_neg h, BrauerNesbitt.charpoly_lsmul_eq_zero ((hbN j b).2 (Ne.symm h)), hrm_zero]
      rw [hrmM, hrmN, hChar (e b)]
    by_cases hM : Γêâ i : Fin cM.length, bM i = b
    ┬╖ obtain Γƒ¿iΓéÇ, hiΓéÇΓƒ⌐ := hM
      let dΓéÇ : Γäò := Module.finrank k (bnFactor cM iΓéÇ)
      have hdΓéÇ : 0 < dΓéÇ := by
        haveI : Nontrivial (bnFactor cM iΓéÇ) := IsSimpleModule.nontrivial A (bnFactor cM iΓéÇ)
        exact Module.finrank_pos
      have hsumM : (Γêæ i : Fin cM.length, if bM i = b then Module.finrank k (bnFactor cM i) else 0)
          = Fintype.card {i : Fin cM.length // bM i = b} * dΓéÇ := by
        have : ΓêÇ i : Fin cM.length,
            (if bM i = b then Module.finrank k (bnFactor cM i) else 0)
              = (if bM i = b then dΓéÇ else 0) := by
          intro i
          by_cases h : bM i = b
          ┬╖ rw [if_pos h, if_pos h]
            obtain Γƒ¿eqvΓƒ⌐ := hsameM i iΓéÇ (h.trans hiΓéÇ.symm)
            exact (eqv.restrictScalars k).finrank_eq
          ┬╖ rw [if_neg h, if_neg h]
        simp_rw [this, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          smul_eq_mul]
        congr 1
        exact (Fintype.card_subtype _).symm
      have hsumN : (Γêæ j : Fin cN.length, if bN j = b then Module.finrank k (bnFactor cN j) else 0)
          = Fintype.card {j : Fin cN.length // bN j = b} * dΓéÇ := by
        have : ΓêÇ j : Fin cN.length,
            (if bN j = b then Module.finrank k (bnFactor cN j) else 0)
              = (if bN j = b then dΓéÇ else 0) := by
          intro j
          by_cases h : bN j = b
          ┬╖ rw [if_pos h, if_pos h]
            obtain Γƒ¿eqvΓƒ⌐ := hsameMN iΓéÇ j (hiΓéÇ.trans h.symm)
            exact (eqv.restrictScalars k).finrank_eq.symm
          ┬╖ rw [if_neg h, if_neg h]
        simp_rw [this, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          smul_eq_mul]
        congr 1
        exact (Fintype.card_subtype _).symm
      rw [hsumM, hsumN] at heq
      exact Nat.eq_of_mul_eq_mul_right hdΓéÇ heq
    ┬╖ have hN : ┬¼ Γêâ j : Fin cN.length, bN j = b := by
        rintro Γƒ¿jΓéÇ, hjΓéÇΓƒ⌐
        have hM0 : (Γêæ i : Fin cM.length, if bM i = b then Module.finrank k (bnFactor cM i) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          rw [if_neg (fun h => hM Γƒ¿i, hΓƒ⌐)]
        rw [hM0] at heq
        have hpos : 0 < Module.finrank k (bnFactor cN jΓéÇ) := by
          haveI : Nontrivial (bnFactor cN jΓéÇ) := IsSimpleModule.nontrivial A (bnFactor cN jΓéÇ)
          exact Module.finrank_pos
        have hle : Module.finrank k (bnFactor cN jΓéÇ)
            Γëñ Γêæ j : Fin cN.length, if bN j = b then Module.finrank k (bnFactor cN j) else 0 := by
          have := Finset.single_le_sum (s := Finset.univ)
            (f := fun j : Fin cN.length => if bN j = b then Module.finrank k (bnFactor cN j) else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ jΓéÇ)
          rwa [if_pos hjΓéÇ] at this
        omega
      have hc1 : Fintype.card {i : Fin cM.length // bM i = b} = 0 :=
        Fintype.card_eq_zero_iff.mpr Γƒ¿fun x => hM Γƒ¿x.1, x.2Γƒ⌐Γƒ⌐
      have hc2 : Fintype.card {j : Fin cN.length // bN j = b} = 0 :=
        Fintype.card_eq_zero_iff.mpr Γƒ¿fun x => hN Γƒ¿x.1, x.2Γƒ⌐Γƒ⌐
      rw [hc1, hc2]
  -- Glue the fiberwise bijections into a permutation of composition factors.
  let eIdx : Fin cM.length Γëâ Fin cN.length :=
    (Equiv.sigmaFiberEquiv bM).symm.trans
      ((Equiv.sigmaCongrRight fun b => Fintype.equivOfCardEq (hcard b)).trans
        (Equiv.sigmaFiberEquiv bN))
  have hblock : ΓêÇ i : Fin cM.length, bN (eIdx i) = bM i := by
    intro i
    exact (Fintype.equivOfCardEq (hcard (bM i)) Γƒ¿i, rflΓƒ⌐).2
  have hLen : cM.length = cN.length := by
    simpa using Fintype.card_congr eIdx
  let ╧â : Equiv.Perm (Fin cM.length) := eIdx.trans (finCongr hLen.symm)
  have hcast : ΓêÇ {a b : Γäò} (h : a = b) (x : Fin b),
      (h Γû╕ (finCongr h.symm x) : Fin b) = x := by
    intro a b h x
    subst h
    rfl
  refine Γƒ¿cM, cN, hLen, ╧â, fun i => ?_Γƒ⌐
  have hidx : (hLen Γû╕ ╧â i : Fin cN.length) = eIdx i := hcast hLen (eIdx i)
  rw [hidx]
  exact hsameMN i (eIdx i) (hblock i).symm
