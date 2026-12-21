import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Analysis.Complex.Basic

/-!
# Dynamical Mordell–Lang for Kähler manifolds

Source: https://mathoverflow.net/questions/228996 (user47305)
Clarification: https://mathoverflow.net/questions/228996#comment565532_228996
Credit: @destroy314

We take the compact Kähler analogue of the projective question. As the
author specifies in the comments, the map is biholomorphic and V is a
Kähler submanifold. We use a closed complex submanifold, with the induced
Kähler form. There is no requirement that the automorphism preserve a form.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_228996

noncomputable section

abbrev Cn (n : ℕ) := Fin n → ℂ

variable {n : ℕ}

/-- Real Hessian in the affine coordinates of a complex chart. -/
def hess (u : Cn n → ℝ) (z v w : Cn n) : ℝ :=
  fderiv ℝ (fderiv ℝ u) z v w

/-- The real metric of a local Kähler potential, with a fixed normalization. -/
def levi (u : Cn n → ℝ) (z v w : Cn n) : ℝ :=
  hess u z v w + hess u z (Complex.I • v) (Complex.I • w)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Cn n) X]

/-- Local strictly plurisubharmonic potentials whose Levi forms agree
under holomorphic coordinate changes. -/
def KahlerPotentials (u : X → Cn n → ℝ) : Prop :=
  (∀ p : X, ContDiffOn ℝ ∞ (u p) (chartAt (Cn n) p).target ∧
    ∀ z ∈ (chartAt (Cn n) p).target, ∀ v : Cn n, v ≠ 0 → 0 < levi (u p) z v v) ∧
  ∀ p q : X, ∀ z ∈ (chartAt (Cn n) p).target,
    (chartAt (Cn n) p).symm z ∈ (chartAt (Cn n) q).source →
    ∀ v w : Cn n,
      let F := fun y => chartAt (Cn n) q ((chartAt (Cn n) p).symm y)
      levi (u p) z v w = levi (u q) (F z) (fderiv ℂ F z v) (fderiv ℂ F z w)

/-- Finitely many exceptional times and finitely many one-sided arithmetic
progressions of positive step, with iterates indexed from zero. -/
def ReturnPattern (S : Set ℕ) : Prop :=
  ∃ (F : Finset ℕ) (P : Finset (ℕ × ℕ)), (∀ a ∈ P, 0 < a.2) ∧
    ∀ k : ℕ, k ∈ S ↔ k ∈ F ∨ ∃ a ∈ P, ∃ j : ℕ, k = a.1 + a.2 * j

theorem main :
    ∀ (m : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ChartedSpace (Cn m) M] [IsManifold 𝓘(ℂ, Cn m) ω M],
      (∃ u : M → Cn m → ℝ, KahlerPotentials u) →
      ∀ (d : ℕ) (V : Type*) [TopologicalSpace V] [T2Space V] [SecondCountableTopology V]
        [CompactSpace V] [ChartedSpace (Cn d) V] [IsManifold 𝓘(ℂ, Cn d) ω V]
        (i : V → M), Manifold.IsSmoothEmbedding 𝓘(ℂ, Cn d) 𝓘(ℂ, Cn m) ω i →
      ∀ (φ : Diffeomorph 𝓘(ℂ, Cn m) 𝓘(ℂ, Cn m) M M ω) (p : M), p ∈ Set.range i →
        ReturnPattern {k : ℕ | (⇑φ)^[k] p ∈ Set.range i} := by
  sorry

end

end OMA.S_mo_228996
