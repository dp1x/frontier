import Mathlib
import Solution.BrauerNesbitt.Basic
import Solution.BrauerNesbitt.Filtration
import Solution.BrauerNesbitt.Semisimple

/-!
# Brauer–Nesbitt Theorem (characteristic-polynomial form, arbitrary characteristic)
-/

namespace BrauerNesbitt

open Polynomial

universe u v w

/-- `rootMultiplicity` converts finite products of nonzero polynomials into sums. -/
lemma rootMultiplicity_finset_prod {ι k : Type*} [Field k]
    (s : Finset ι) (f : ι → Polynomial k) (hf : ∀ i ∈ s, f i ≠ 0) (r : k) :
    (∏ i ∈ s, f i).rootMultiplicity r = ∑ i ∈ s, (f i).rootMultiplicity r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact Polynomial.rootMultiplicity_eq_zero (p := (1 : Polynomial k)) (x := r) (by simp)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : (∏ i ∈ s, f i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hfa hfs),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma rootMultiplicity_one_X_sub_one_pow {k : Type*} [Field k] (d : ℕ) :
    ((X - 1 : Polynomial k) ^ d).rootMultiplicity 1 = d := by
  induction d with
  | zero =>
    rw [pow_zero]
    exact Polynomial.rootMultiplicity_eq_zero (p := (1 : Polynomial k)) (x := (1 : k)) (by simp)
  | succ d ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul]
    · rw [ih]
      have h1 : (X - 1 : Polynomial k) = X - C (1 : k) := by simp
      rw [h1, Polynomial.rootMultiplicity_X_sub_C_self]
    · exact mul_ne_zero (pow_ne_zero d (by
        intro h; have := congrArg (eval (0 : k)) h; simp at this))
        (by intro h; have := congrArg (eval (0 : k)) h; simp at this)

lemma rootMultiplicity_one_X_pow {k : Type*} [Field k] (d : ℕ) :
    ((X : Polynomial k) ^ d).rootMultiplicity 1 = 0 := by
  apply Polynomial.rootMultiplicity_eq_zero
  simp

/-- Each factor of a `CompositionSeries (Submodule A M)` is a simple `A`-module. -/
lemma isSimpleModule_bnFactor {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    (c : CompositionSeries (Submodule A M)) (i : Fin c.length) :
    IsSimpleModule A (bnFactor c i) := by
  have hcov : c i.castSucc ⋖ c i.succ := c.step i
  let T : Submodule A (c i.succ) := (c i.castSucc).comap (c i.succ).subtype
  have hcoatom : IsCoatom T := by
    refine ⟨?_, fun W hTW => ?_⟩
    · intro htop
      apply hcov.ne
      apply le_antisymm hcov.le
      intro x hx
      have : (⟨x, hx⟩ : c i.succ) ∈ T := htop ▸ trivial
      exact this
    · have hmap_gt : c i.castSucc < W.map (c i.succ).subtype := by
        refine lt_of_le_of_ne ?_ ?_
        · intro x hx
          have : (⟨x, hcov.le hx⟩ : c i.succ) ∈ T := hx
          exact ⟨⟨x, hcov.le hx⟩, hTW.le this, rfl⟩
        · intro heq
          apply hTW.ne
          ext ⟨x, hx⟩
          constructor
          · intro hT; exact hTW.le hT
          · intro hW
            have : x ∈ c i.castSucc := heq ▸ ⟨⟨x, hx⟩, hW, rfl⟩
            exact this
      have hmap_le : W.map (c i.succ).subtype ≤ c i.succ := by
        rintro _ ⟨⟨x, hx⟩, _, rfl⟩; exact hx
      have hmap_eq : W.map (c i.succ).subtype = c i.succ :=
        eq_of_le_of_not_lt hmap_le (fun hlt => hcov.2 hmap_gt hlt)
      rw [eq_top_iff]
      intro ⟨x, hx⟩ _
      have hxW : x ∈ W.map (c i.succ).subtype := by
        simpa only [hmap_eq] using hx
      rcases hxW with ⟨⟨y, hy⟩, hyW, hxy⟩
      have : (⟨y, hy⟩ : c i.succ) = ⟨x, hx⟩ := Subtype.ext hxy
      exact this ▸ hyW
  exact (isSimpleModule_iff_isCoatom (R := A) (M := c i.succ) (m := T)).mpr hcoatom

/-- Helper to cancel `cast` on `finCongr`. -/
private lemma cast_finCongr {a b : ℕ} (h : a = b) (x : Fin b) :
    (h ▸ finCongr h.symm x : Fin b) = x := by
  cases h; rfl

lemma rootMultiplicity_block_of_series
    {k : Type u} [Field k]
    {A : Type v} [Ring A] [Algebra k A] [FiniteDimensional k A]
    {X : Type w} [AddCommGroup X] [Module A X] [Module k X]
    [IsScalarTower k A X] [FiniteDimensional k X]
    (bd : BlockData k A) (c : CompositionSeries (Submodule A X))
    (hh : c.head = ⊥) (hl : c.last = ⊤) (b : Fin bd.numBlocks) :
    letI : ∀ i : Fin c.length, IsSimpleModule A (bnFactor c i) :=
      isSimpleModule_bnFactor c
    ((Algebra.lsmul k k X (bd.idem b)).charpoly).rootMultiplicity 1 =
      ∑ i ∈ Finset.univ.filter
        (fun i : Fin c.length => blockOf bd (bnFactor c i) = b),
        Module.finrank k (bnFactor c i) := by
  letI : ∀ i : Fin c.length, IsSimpleModule A (bnFactor c i) :=
    isSimpleModule_bnFactor c
  rw [charpoly_eq_prod_factors c hh hl (bd.idem b)]
  rw [rootMultiplicity_finset_prod _ _ (fun i _ => (LinearMap.charpoly_monic _).ne_zero)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  letI : IsSimpleModule A (bnFactor c i) := isSimpleModule_bnFactor c i
  by_cases hb : blockOf bd (bnFactor c i) = b
  · rw [if_pos hb]
    have hid : Algebra.lsmul k k (bnFactor c i) (bd.idem b) = LinearMap.id := by
      refine LinearMap.ext fun s => ?_
      change bd.idem b • s = s
      simpa only [hb] using (blockOf_idem_self bd (bnFactor c i) s)
    rw [hid, charpoly_id_eq, rootMultiplicity_one_X_sub_one_pow]
  · rw [if_neg hb]
    have hzero : Algebra.lsmul k k (bnFactor c i) (bd.idem b) = 0 := by
      refine LinearMap.ext fun s => ?_
      change bd.idem b • s = 0
      have hne : b ≠ blockOf bd (bnFactor c i) := Ne.symm hb
      exact blockOf_idem_ne (b := b) bd (bnFactor c i) hne s
    rw [hzero, charpoly_zero_eq, rootMultiplicity_one_X_pow]

set_option maxHeartbeats 1000000 in
theorem brauer_nesbitt_charpoly
    {k : Type*} [Field k]
    {A : Type*} [Ring A] [Algebra k A] [FiniteDimensional k A]
    {M N : Type*} [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
    [FiniteDimensional k M]
    [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N]
    [FiniteDimensional k N]
    (hChar : ∀ a : A,
      (Algebra.lsmul k k M a).charpoly = (Algebra.lsmul k k N a).charpoly) :
    ∃ (cM : CompositionSeries (Submodule A M)) (cN : CompositionSeries (Submodule A N))
      (hLen : cM.length = cN.length) (σ : Equiv.Perm (Fin cM.length)),
      ∀ i : Fin cM.length,
        Nonempty (bnFactor cM i ≃ₗ[A] bnFactor cN (hLen ▸ σ i)) := by
  classical
  let bd := mkBlockData k A
  obtain ⟨cM, hHeadM, hLastM⟩ := exists_full_compositionSeries (k := k) (A := A) (M := M)
  obtain ⟨cN, hHeadN, hLastN⟩ := exists_full_compositionSeries (k := k) (A := A) (M := N)
  haveI : ∀ i : Fin cM.length, IsSimpleModule A (bnFactor cM i) :=
    isSimpleModule_bnFactor cM
  haveI : ∀ j : Fin cN.length, IsSimpleModule A (bnFactor cN j) :=
    isSimpleModule_bnFactor cN
  let blockM : Fin cM.length → Fin bd.numBlocks :=
    fun i => blockOf bd (bnFactor cM i)
  let blockN : Fin cN.length → Fin bd.numBlocks :=
    fun j => blockOf bd (bnFactor cN j)
  have hmultM := rootMultiplicity_block_of_series bd cM hHeadM hLastM
  have hmultN := rootMultiplicity_block_of_series bd cN hHeadN hLastN
  -- Same block ⇒ same `k`-dimension (because `A`-linear equivalence is `k`-linear via `IsScalarTower`).
  have hdim_eq : ∀ (b : Fin bd.numBlocks)
      (S₁ S₂ : Type _) [AddCommGroup S₁] [Module A S₁] [Module k S₁]
      [IsScalarTower k A S₁] [IsSimpleModule A S₁]
      [AddCommGroup S₂] [Module A S₂] [Module k S₂]
      [IsScalarTower k A S₂] [IsSimpleModule A S₂],
      blockOf bd S₁ = b → blockOf bd S₂ = b →
      Module.finrank k S₁ = Module.finrank k S₂ := by
    intro b S₁ S₂ _ _ _ _ _ _ _ _ _ _ h₁ h₂
    obtain ⟨e⟩ := same_block_equiv bd b S₁ S₂ h₁ h₂
    exact LinearEquiv.finrank_eq (e.restrictScalars k)
  -- Block fiber cardinalities agree.
  have hcard_eq : ∀ b : Fin bd.numBlocks,
      (Finset.univ.filter (fun i : Fin cM.length => blockM i = b)).card =
      (Finset.univ.filter (fun j : Fin cN.length => blockN j = b)).card := by
    intro b
    have heq := congrArg (fun p : Polynomial k => p.rootMultiplicity 1) (hChar (bd.idem b))
    rw [hmultM b, hmultN b] at heq
    set fM := Finset.univ.filter (fun i : Fin cM.length => blockM i = b)
    set fN := Finset.univ.filter (fun j : Fin cN.length => blockN j = b)
    by_cases hMempty : fM = ∅
    · rw [hMempty, Finset.card_empty]
      by_contra hne
      have hNne : fN.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero (Ne.symm hne))
      obtain ⟨j₀, hj₀⟩ := hNne
      have hpos : 0 < Module.finrank k (bnFactor cN j₀) := by
        have hnt : Nontrivial (bnFactor cN j₀) := IsSimpleModule.nontrivial A _
        exact Module.finrank_pos
      rw [hMempty, Finset.sum_empty] at heq
      have hge : Module.finrank k (bnFactor cN j₀) ≤ ∑ j ∈ fN, Module.finrank k (bnFactor cN j) :=
        Finset.single_le_sum
          (fun j _ => Nat.zero_le (Module.finrank k (bnFactor cN j))) hj₀
      omega
    · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hMempty
      have hi₀b : blockM i₀ = b := (Finset.mem_filter.mp hi₀).2
      set d₀ := Module.finrank k (bnFactor cM i₀)
      have hd₀pos : 0 < d₀ := by
        haveI : Nontrivial (bnFactor cM i₀) := IsSimpleModule.nontrivial A _
        exact Module.finrank_pos
      have hsumM : ∑ i ∈ fM, Module.finrank k (bnFactor cM i) = fM.card * d₀ := by
        have hconst : ∀ i ∈ fM, Module.finrank k (bnFactor cM i) = d₀ := fun i hi => by
          have hib : blockOf bd (bnFactor cM i) = b := by
            simpa [blockM] using (Finset.mem_filter.mp hi).2
          simpa [d₀] using
            hdim_eq b (bnFactor cM i) (bnFactor cM i₀) hib hi₀b
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      have hsumN : ∑ j ∈ fN, Module.finrank k (bnFactor cN j) = fN.card * d₀ := by
        have hconst : ∀ j ∈ fN, Module.finrank k (bnFactor cN j) = d₀ := fun j hj => by
          have hjb : blockOf bd (bnFactor cN j) = b := by
            simpa [blockN] using (Finset.mem_filter.mp hj).2
          simpa [d₀] using
            hdim_eq b (bnFactor cN j) (bnFactor cM i₀) hjb hi₀b
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      rw [hsumM, hsumN] at heq
      exact Nat.eq_of_mul_eq_mul_right hd₀pos heq
  -- Glue per-block equivalences via `Equiv.sigmaFiberEquiv`.
  have hfiber : ∀ b : Fin bd.numBlocks,
      Nonempty ({i : Fin cM.length // blockM i = b} ≃
                {j : Fin cN.length // blockN j = b}) :=
    fun b => ⟨Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using hcard_eq b)⟩
  let fEquiv : ∀ b : Fin bd.numBlocks,
      {i : Fin cM.length // blockM i = b} ≃
        {j : Fin cN.length // blockN j = b} :=
    fun b => Classical.choice (hfiber b)
  let eTotal : Fin cM.length ≃ Fin cN.length :=
    (Equiv.sigmaFiberEquiv blockM).symm.trans
      ((Equiv.sigmaCongrRight fEquiv).trans (Equiv.sigmaFiberEquiv blockN))
  have hLen : cM.length = cN.length := by simpa using Fintype.card_congr eTotal
  let σ : Equiv.Perm (Fin cM.length) := eTotal.trans (finCongr hLen.symm)
  refine ⟨cM, cN, hLen, σ, fun i => ?_⟩
  have hσ_eq : (hLen ▸ σ i : Fin cN.length) = eTotal i := cast_finCongr hLen (eTotal i)
  have hblk : blockN (eTotal i) = blockM i := by
    exact (fEquiv (blockM i) ⟨i, rfl⟩).2
  rw [hσ_eq]
  exact same_block_equiv bd (blockM i) (bnFactor cM i) (bnFactor cN (eTotal i)) rfl hblk

end BrauerNesbitt
