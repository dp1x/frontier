import Mathlib

/-!
# Fundamental group of a small Zariski open set

Source: https://mathoverflow.net/questions/316622/fundamental-group-of-small-zariski-open-set

Let `Y` be an integral affine variety over ℂ with function field `K`.
The question asks for a sufficiently small nonempty Zariski open set of `Y` which
is a `K(π,1)` in the classical topology, with `π` the absolute Galois
group of `K`. Here sufficiently small means that such an open can be found
inside any given nonempty Zariski open of `Y`. A `K(π,1)` is expressed by
path connectedness, a fundamental group isomorphic to `π`, and trivial
higher homotopy groups. In characteristic zero the algebraic closure is
separable, so it is used for the absolute Galois group.

The group requirement is the literal one in the question. In SGA 4½,
Exposé I, §2.4.1, the absolute Galois group instead belongs to the generic
point viewed in the étale topology.
-/

namespace OMA.S_mo_316622
noncomputable section

/-- Complex points of the affine variety with coordinate ring `A`. -/
abbrev ComplexPoint (A : Type) [CommRing A] [Algebra ℂ A] := A →ₐ[ℂ] ℂ

/-- The classical topology is induced by evaluating all coordinate functions. -/
instance (A : Type) [CommRing A] [Algebra ℂ A] : TopologicalSpace (ComplexPoint A) :=
  TopologicalSpace.induced (fun (p : ComplexPoint A) (a : A) => p a) inferInstance

/-- The scheme point underneath a complex point. -/
noncomputable def schemePoint {A : Type} [CommRing A] [Algebra ℂ A] (p : ComplexPoint A) :
    PrimeSpectrum A :=
  ⟨RingHom.ker p.toRingHom, RingHom.ker_isPrime p.toRingHom⟩

/-- The complex points of a Zariski open, with their classical topology. -/
abbrev OpenPoint {A : Type} [CommRing A] [Algebra ℂ A] (U : Set (PrimeSpectrum A)) :=
  {p : ComplexPoint A // schemePoint p ∈ U}

theorem main :
    ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A],
      ∀ V : Set (PrimeSpectrum A), IsOpen V → V.Nonempty →
        ∃ U : Set (PrimeSpectrum A), IsOpen U ∧ U ⊆ V ∧
          ∃ p : OpenPoint U, PathConnectedSpace (OpenPoint U) ∧
            Nonempty (FundamentalGroup (OpenPoint U) p ≃*
              Field.absoluteGaloisGroup (FractionRing A)) ∧
            ∀ n : ℕ, 2 ≤ n → Subsingleton (HomotopyGroup.Pi n (OpenPoint U) p) := by
  sorry

end

end OMA.S_mo_316622
