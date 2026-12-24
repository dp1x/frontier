import Mathlib

namespace BrauerNesbitt

/-- The `i`-th composition factor of a composition series of `A`-submodules of `M`,
as an `A`-module: the successive quotient `s(i+1) / s(i)`.
(Identical copy of the definition in `Challenge.lean`.) -/
@[reducible] def bnFactor {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    (s : CompositionSeries (Submodule A M)) (i : Fin s.length) :=
  (s.toFun i.succ : Submodule A M) ⧸ (s.toFun i.castSucc).comap (s.toFun i.succ).subtype

variable {k A M : Type*} [Field k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
  [FiniteDimensional k M] [FiniteDimensional k A]

/-- Every finite-dimensional `A`-module has a composition series. -/
theorem exists_compositionSeries :
    ∃ s : CompositionSeries (Submodule A M), s.head = ⊥ ∧ s.last = ⊤ := by
  haveI : IsNoetherian A M := isNoetherian_of_tower k inferInstance
  haveI : IsArtinian A M := isArtinian_of_tower k inferInstance
  exact exists_compositionSeries_of_isNoetherian_isArtinian A M

/-- Composition factors of a composition series are simple modules. -/
theorem isSimpleModule_bnFactor (s : CompositionSeries (Submodule A M)) (i : Fin s.length) :
    IsSimpleModule A (bnFactor s i) :=
  (covBy_iff_quot_is_simple (s.step i).le).mp (s.step i)

/-- Characteristic polynomials of `lsmul a` are invariant under `A`-linear isomorphism. -/
theorem charpoly_lsmul_congr {S T : Type*} [AddCommGroup S] [Module A S] [Module k S]
    [IsScalarTower k A S] [AddCommGroup T] [Module A T] [Module k T] [IsScalarTower k A T]
    (e : S ≃ₗ[A] T) (a : A) :
    (Algebra.lsmul k k S a).charpoly = (Algebra.lsmul k k T a).charpoly := by
  have hconj : (e.restrictScalars k).conj (Algebra.lsmul k k T a)
      = Algebra.lsmul k k S a := by
    ext s
    simp [LinearEquiv.conj_apply, Algebra.lsmul_apply, e.map_smul]
  rw [← hconj, LinearEquiv.charpoly_conj]

/-- Multiplicativity of characteristic polynomials in a short exact sequence
`U ↪ M ↠ M ⧸ U` for the action of `a : A`. -/
theorem charpoly_shortExact (U : Submodule A M) (a : A) :
    (Algebra.lsmul k k M a).charpoly
      = (Algebra.lsmul k k U a).charpoly * (Algebra.lsmul k k (M ⧸ U) a).charpoly := by
  sorry

/-- The characteristic polynomial on the top of a composition series with head `⊥`
is the product of the characteristic polynomials on the composition factors. -/
theorem charpoly_last_eq_prod (a : A) (s : CompositionSeries (Submodule A M))
    (hs0 : s.head = ⊥) :
    (Algebra.lsmul k k s.last a).charpoly
      = ∏ i : Fin s.length, (Algebra.lsmul k k (bnFactor s i) a).charpoly := by
  sorry

/-- Product formula over a composition series from `⊥` to `⊤`. -/
theorem charpoly_eq_prod (a : A) (s : CompositionSeries (Submodule A M))
    (hs0 : s.head = ⊥) (hs1 : s.last = ⊤) :
    (Algebra.lsmul k k M a).charpoly
      = ∏ i : Fin s.length, (Algebra.lsmul k k (bnFactor s i) a).charpoly := by
  rw [← charpoly_last_eq_prod a s hs0, hs1]
  exact (charpoly_lsmul_congr Submodule.topEquiv a).symm

end BrauerNesbitt
