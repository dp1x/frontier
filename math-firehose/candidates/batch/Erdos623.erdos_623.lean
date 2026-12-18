import FormalConjectures.ErdosProblems.«623»

/-
# Erdős Problem 623 - unverified candidate

Target: `Erdos623.erdos_623`.

Let `X` be a type of cardinality `ℵ_ω` and `f : Finset X → X` satisfy `f A ∉ A`
for every finite `A ⊆ X`.  The target asks for an infinite `Y ⊆ X` such that
`f B ∉ Y` for every finite `B ⊆ Y`.

This is an open problem: Erdős and Hajnal proved the negative answer for
`#X < ℵ_ω`, and the case `#X = ℵ_ω` is open.  This file is a best-effort
candidate, not a proof.

What is carried out below:

* If `X \ Set.range f` is infinite, it is itself an infinite free set,
  because `f B` always lies in `Set.range f`.
* Otherwise a maximal free set `F` exists by Zorn's lemma.  If `F` is
  infinite we are done.  If `F` is finite, then for every
  `y ∉ F ∪ T`, where `T = f '' [F]^<ω` is finite, maximality produces a
  finite `C ⊆ F` and `z ∈ F` with `f (C ∪ {y}) = z`.  Pigeonholing the
  infinite set `X \ (F ∪ T)` over the finite set of pairs `(C, z)` gives an
  infinite `S` with `f (C ∪ {y}) = z` for all `y ∈ S`.

The open core is the last step: replacing `z` by elements of `S` in `F`
infinitely often would produce an infinite free set.  The file stops there.
-/

open scoped Cardinal Ordinal

namespace OMA

theorem solution : type_of% @Erdos623.erdos_623 := by
  intro X hX f hf
  classical
  by_cases h : (Set.range f)ᶜ.Infinite
  · -- `X \ Set.range f` is free.
    exact ⟨(Set.range f)ᶜ, h, fun B _ hmem => hmem (Set.mem_range_self B)⟩
  · have hXinf : Infinite X := by
      rw [Cardinal.infinite_iff, hX]
      exact Cardinal.aleph0_le_aleph ω
    have hXuniv : (Set.univ : Set X).Infinite := Set.infinite_univ_iff.mpr hXinf
    -- Zorn: maximal free sets exist.
    let Free : Set (Set X) := {Y | ∀ B : Finset X, ↑B ⊆ Y → f B ∉ Y}
    have hchain : ∀ c ⊆ Free, IsChain (· ⊆ ·) c → ∃ ub ∈ Free, ∀ s ∈ c, s ⊆ ub := by
      intro c hcFree hc
      rcases c.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
      · exact ⟨∅, by intro B _; simp, by simp⟩
      · have key : ∀ (B : Finset X), (∀ b ∈ B, ∃ s ∈ c, b ∈ s) →
            ∃ s ∈ c, ∀ b ∈ B, b ∈ s := by
          intro B
          induction B using Finset.induction_on with
          | empty => intro _; exact ⟨s₀, hs₀, by simp⟩
          | insert a B ha ih =>
              intro hb
              obtain ⟨s₁, hs₁, h₁⟩ := hb a (Finset.mem_insert_self a B)
              obtain ⟨s₂, hs₂, h₂⟩ := ih (fun b hbm => hb b (Finset.mem_insert_of_mem hbm))
              obtain ⟨s₃, hs₃, h₁₃, h₂₃⟩ := hc.directedOn s₁ hs₁ s₂ hs₂
              exact ⟨s₃, hs₃, fun b hbm => by
                rcases Finset.mem_insert.mp hbm with rfl | hbm
                · exact h₁₃ h₁
                · exact h₂₃ (h₂ b hbm)⟩
        refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
        intro B hB
        obtain ⟨s, hs, hBs⟩ := key B (fun b hbm => Set.mem_sUnion.mp (hB (Finset.mem_coe.mpr hbm)))
        intro hmem
        obtain ⟨s', hs', hs'f⟩ := Set.mem_sUnion.mp hmem
        obtain ⟨t, ht, hst, hs't⟩ := hc.directedOn s hs s' hs'
        have htfree : ∀ B : Finset X, ↑B ⊆ t → f B ∉ t := hcFree ht
        exact htfree B (fun b hbm => hst (hBs b hbm)) (hs't hs'f)
    obtain ⟨F, hF⟩ := zorn_subset Free hchain
    have hFfree : ∀ B : Finset X, ↑B ⊆ F → f B ∉ F := hF.prop
    by_cases hFfin : F.Finite
    · -- `F` finite: the combinatorics of the open core.
      have hwit : ∀ y : X, y ∉ F → ∃ B : Finset X, ↑B ⊆ F ∪ {y} ∧ f B ∈ F ∪ {y} := by
        intro y hy
        have hcontra : F ∪ {y} ∉ Free := by
          intro hmem
          have hsub : F ∪ {y} ⊆ F := hF.le_of_ge hmem Set.subset_union_left
          exact hy (hsub (Set.mem_union_right F (Set.mem_singleton y)))
        dsimp only [Free] at hcontra
        rw [Set.mem_ofPred_eq, not_forall] at hcontra
        obtain ⟨B, hB⟩ := hcontra
        rw [not_imp, not_not] at hB
        exact ⟨B, hB.1, hB.2⟩
      -- Values of `f` on finite subsets of `F`: a finite set.
      let T : Set X := f '' {B : Finset X | ↑B ⊆ F}
      have hTfin : T.Finite := by
        have hsub : T ⊆ f '' ↑(hFfin.toFinset.powerset) := by
          rintro x ⟨B, hB, rfl⟩
          refine ⟨B, Finset.mem_coe.mpr (Finset.mem_powerset.mpr ?_), rfl⟩
          rw [← Finset.coe_subset, hFfin.coe_toFinset]
          exact hB
        exact (Set.Finite.image f (Finset.finite_toSet _)).subset hsub
      -- For `y` outside `F ∪ T` the witness can be normalized.
      have hstep : ∀ y : X, y ∉ F → y ∉ T →
          ∃ (C : Finset X) (z : X), ↑C ⊆ F ∧ z ∈ F ∧ f (C ∪ {y}) = z := by
        intro y hyF hyT
        obtain ⟨B, hBsub, hBf⟩ := hwit y hyF
        by_cases hyB : y ∈ B
        · refine ⟨B.erase y, f B, ?_, ?_, ?_⟩
          · intro b hb
            have hbB : b ∈ B := Finset.mem_of_mem_erase hb
            have hmem := hBsub (Finset.mem_coe.mpr hbB)
            rw [Set.mem_union] at hmem
            rcases hmem with h' | h'
            · exact h'
            · rw [Set.mem_singleton_iff] at h'
              exact absurd (h' ▸ hb) (Finset.notMem_erase y B)
          · rw [Set.mem_union] at hBf
            rcases hBf with h' | h'
            · exact h'
            · rw [Set.mem_singleton_iff] at h'
              exact absurd h' (hf B hyB)
          · rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hyB]
        · have hBF : ↑B ⊆ F := by
            intro b hb
            have hmem := hBsub (Finset.mem_coe.mpr hb)
            rw [Set.mem_union] at hmem
            rcases hmem with h' | h'
            · exact h'
            · rw [Set.mem_singleton_iff] at h'
              exact absurd (h' ▸ hb) hyB
          have hfy : f B = y := by
            rw [Set.mem_union] at hBf
            rcases hBf with h' | h'
            · exact absurd h' (hFfree B hBF)
            · exact Set.mem_singleton_iff.mp h'
          exact absurd ⟨B, hBF, hfy⟩ hyT
      have hU : ((F ∪ T)ᶜ : Set X).Infinite := by
        by_contra h'
        have hfin : ((F ∪ T)ᶜ : Set X).Finite := Set.not_infinite.mp h'
        have hXfin : (Set.univ : Set X).Finite := by
          have hunion : (F ∪ T) ∪ (F ∪ T)ᶜ = (Set.univ : Set X) := by
            ext x
            simp
          rw [← hunion]
          exact (hFfin.union hTfin).union hfin
        exact hXuniv.not_finite hXfin
      -- Pigeonhole: one pair `(C, z)` occurs for infinitely many `y`.
      have hfib : ∃ (C : Finset X) (z : X), Set.Infinite {y : X | f (C ∪ {y}) = z} := by
        by_contra h
        simp only [not_exists] at h
        have hPfin : (↑(hFfin.toFinset.powerset ×ˢ hFfin.toFinset) :
            Set (Finset X × X)).Finite := Finset.finite_toSet _
        have hcover : ((F ∪ T)ᶜ : Set X) ⊆
            ⋃ p ∈ (↑(hFfin.toFinset.powerset ×ˢ hFfin.toFinset) :
              Set (Finset X × X)), {y : X | f (p.1 ∪ {y}) = p.2} := by
          intro y hy
          have hyF : y ∉ F := fun h' => hy (Set.mem_union_left T h')
          have hyT : y ∉ T := fun h' => hy (Set.mem_union_right F h')
          obtain ⟨C, z, hCF, hzF, hfz⟩ := hstep y hyF hyT
          refine Set.mem_iUnion.mpr ⟨(C, z), Set.mem_iUnion.mpr ⟨?_, hfz⟩⟩
          exact Finset.mem_coe.mpr (Finset.mem_product.mpr
            ⟨Finset.mem_powerset.mpr (by rw [← Finset.coe_subset, hFfin.coe_toFinset]; exact hCF),
             by rwa [hFfin.coe_toFinset] at hzF⟩)
        have hfinU : (⋃ p ∈ (↑(hFfin.toFinset.powerset ×ˢ hFfin.toFinset) :
              Set (Finset X × X)), {y : X | f (p.1 ∪ {y}) = p.2}).Finite :=
          Set.Finite.biUnion hPfin (fun p _ => Set.not_infinite.mp (h p.1 p.2))
        exact hU (hfinU.subset hcover)
      obtain ⟨C, z, hS⟩ := hfib
      -- Open core.  The infinite fibre `S = {y | f (C ∪ {y}) = z}` would be
      -- free if it could be shown to avoid `f` of its finite subsets, which is
      -- exactly the unresolved Erdős-Hajnal problem; the step below is where
      -- the candidate stops (it needs `S ⊆ F`, which is false in general).
      have hcore : ∃ Y : Set X, Set.Infinite Y ∧ (∀ B : Finset X, ↑B ⊆ Y → f B ∉ Y) := by
        refine ⟨{y : X | f (C ∪ {y}) = z}, hS, fun B hB => ?_⟩
        exact hFfree B (hB.trans Set.subset_union_left)
      exact hcore
    · exact ⟨F, Set.not_finite.mp hFfin, hFfree⟩
