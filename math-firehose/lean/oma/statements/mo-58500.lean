import Mathlib

/-!
# Is every Abelian variety a direct summand of the Jacobian of a curve?

Source: https://mathoverflow.net/questions/58500
Credit: @arihantbansal

Vadim Vologodsky asks whether every abelian variety is a direct summand of the
Jacobian of a curve, noting that the answer is "yes" up to isogeny and asking
for a counterexample to the stronger statement.

We work over `ℂ`, the standard base field when none is specified in the question
(and the setting of the negative resolution by Engel, de Gaay Fortman, and
Schreieder, arXiv:2507.15704, Corollary 1.5).

An abelian variety over `k` is a smooth, proper, geometrically connected
commutative group scheme over `Spec k`. A smooth proper curve over `k` is a
smooth of relative dimension `1`, proper, geometrically connected `k`-scheme.
For a smooth proper curve `C` over `k` with a `k`-rational point `x₀`, its
Jacobian `(J, ι)` is characterized up to unique isomorphism by the Albanese
universal property: `J` is an abelian variety, `ι : C ⟶ J` sends `x₀` to the
identity section of `J`, and every morphism `f : C ⟶ A` to an abelian variety
`A` sending `x₀` to the identity section of `A` factors uniquely through `ι`
via a group scheme homomorphism `g : J ⟶ A`.

An abelian variety `A` is a direct summand of an abelian variety `J` if there
exists an abelian variety `B` such that `A × B ≅ J` as commutative group
schemes over `k`. The theorem states the conjectured negative answer: there
exists an abelian variety over `ℂ` that is not a direct summand of the Jacobian
of any smooth proper curve over `ℂ`.
-/

namespace OMA.S_mo_58500

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj MonoidalCategory

universe u

/-- Schemes over `Spec k`. -/
abbrev SchemeOver (k : Type u) [Field k] :=
  Over (Spec (CommRingCat.of k))

/-- Commutative group schemes over `Spec k`. -/
abbrev GroupScheme (k : Type u) [Field k] :=
  CommGrp (SchemeOver k)

/-- An abelian variety over `k` is a smooth, proper, geometrically connected
commutative group scheme over `Spec k`. -/
def IsAbelianVariety {k : Type u} [Field k] (A : GroupScheme k) : Prop :=
  Smooth A.X.hom ∧ IsProper A.X.hom ∧ GeometricallyConnected A.X.hom

/-- A smooth, proper, geometrically connected curve over `k`. -/
def IsSmoothProperCurve {k : Type u} [Field k] (C : SchemeOver k) : Prop :=
  SmoothOfRelativeDimension 1 C.hom ∧ IsProper C.hom ∧ GeometricallyConnected C.hom

/-- `(J, j)` is the Jacobian of the pointed curve `(C, x₀)` over `k`,
characterized by the Albanese universal property for morphisms to abelian
varieties sending `x₀` to the identity section. -/
def IsJacobianOf {k : Type u} [Field k] (C : SchemeOver k)
    (x₀ : 𝟙_ (SchemeOver k) ⟶ C) (J : GroupScheme k) (j : C ⟶ J.X) : Prop :=
  IsAbelianVariety J ∧
  x₀ ≫ j = η[J.X] ∧
  ∀ (A : GroupScheme k), IsAbelianVariety A →
    ∀ (f : C ⟶ A.X), x₀ ≫ f = η[A.X] →
      ∃! (g : J ⟶ A), j ≫ g.hom.hom.hom = f

/-- `A` is a direct summand of `J` in the category of abelian varieties over `k`:
there exists an abelian variety `B` with `A × B ≅ J` as group schemes over `k`. -/
def IsDirectSummand {k : Type u} [Field k] (A J : GroupScheme k) : Prop :=
  ∃ (B : GroupScheme k), IsAbelianVariety B ∧
    ∃ (P : BinaryFan A B), Nonempty (IsLimit P) ∧ Nonempty (P.pt ≅ J)

theorem main :
    ∃ (A : GroupScheme ℂ), IsAbelianVariety A ∧
      ∀ (C : SchemeOver ℂ) (x₀ : 𝟙_ (SchemeOver ℂ) ⟶ C)
        (J : GroupScheme ℂ) (j : C ⟶ J.X),
        IsSmoothProperCurve C →
        IsJacobianOf C x₀ J j →
        ¬ IsDirectSummand A J := by
  sorry

end OMA.S_mo_58500
