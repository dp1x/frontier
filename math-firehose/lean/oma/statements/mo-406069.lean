import Mathlib

/-!
# Extension of smooth structure on three dimensional topological manifolds

Source: https://mathoverflow.net/questions/406069
Credit: @aysms

Question (as posed): let `M` be a three-dimensional compact topological manifold and `U` an open
subset of `M` homeomorphic to some `C^k` manifold `U'`, `1 ≤ k ≤ ω`. Can the smooth structure on
`U` given by this identification be extended to the whole of `M`? In other words, is there a `C^k`
manifold `M'` homeomorphic to `M` such that `U'` is diffeomorphic to an open subset of `M'`?

Conventions.
* "Topological manifold" is read without boundary: a compact Hausdorff space with an atlas of
  charts to `ℝ³` (`ChartedSpace (EuclideanSpace ℝ (Fin 3)) M` with no smoothness condition).
  Compactness makes it second countable.
* `U'` is a `C^k` manifold without boundary modelled on `ℝ³` (`IsManifold (𝓡 3) k U'`); it is
  three-dimensional by invariance of domain, since it is homeomorphic to an open subset of `M`.
  The smoothness class is `k : WithTop ℕ∞` with `1 ≤ k`, where `k = ω` is `⊤` (analytic) and
  `k = ∞` is `C^∞`.
* "Extending the structure given by the identification `h : U ≃ₜ U'`" is read as the source's
  reformulation together with the compatibility it intends: there is a `C^k` manifold `M'` and a
  homeomorphism `φ : M ≃ₜ M'` such that `φ ∘ h⁻¹` is a `C^k` diffeomorphism from `U'` onto an
  open subset `V` of `M'` (with its induced structure). This says exactly that the structure on
  `M` transported back along `φ` restricts on `U` to the structure transported from `U'` along
  `h`.
* Only the three-dimensional case is stated, the one the source asks about.
* The statement records the affirmative answer, as the question is posed.
-/

namespace OMA.S_mo_406069

open scoped Manifold ContDiff

universe u

theorem main :
    ∀ (k : WithTop ℕ∞), 1 ≤ k →
    ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (U : TopologicalSpace.Opens M)
      (U' : Type u) [TopologicalSpace U'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) U']
      [IsManifold (𝓡 3) k U'] (h : U ≃ₜ U'),
      ∃ (M' : Type u) (topology : TopologicalSpace M'),
        letI : TopologicalSpace M' := topology
        ∃ charts : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M',
          letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M' := charts
          IsManifold (𝓡 3) k M' ∧
            ∃ (φ : M ≃ₜ M') (V : TopologicalSpace.Opens M')
              (ψ : Diffeomorph (𝓡 3) (𝓡 3) U' V k),
              ∀ x : U, (ψ (h x) : M') = φ x := by
  sorry

end OMA.S_mo_406069
