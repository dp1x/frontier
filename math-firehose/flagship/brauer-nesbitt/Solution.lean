import Solution.BrauerNesbitt.Main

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
  exact BrauerNesbitt.brauer_nesbitt_charpoly hChar
