import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.RingTheory.Artinian.Defs
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Representation dimension of Auslander algebras

Mare asks whether any Auslander algebra has representation dimension greater
than four. We use Artin algebras: algebras that are module-finite over a
commutative Artinian base ring. All modules below are left modules. With this
convention the Auslander algebra of a representation-finite algebra is the
opposite endomorphism ring of an additive generator of its finite modules.
Repeating indecomposable summands only changes this algebra up to Morita
equivalence, which preserves representation dimension.

The representation dimension is the infimum of the global dimensions of
the opposite endomorphism rings of finite generator-cogenerators. Thus it
exceeds four precisely when every one of those rings has a module of
projective dimension greater than four.

Source: https://mathoverflow.net/questions/286708
Definitions: C. M. Ringel, https://arxiv.org/abs/1107.1861
Formalization: accorneroluca, with Codex (gpt-6).
-/

namespace OMA.S_mo_286708

universe u

variable {R : Type u} [Ring R]

/-- Every finite module is a direct summand of a finite direct sum of G. -/
def IsAdditiveGenerator (G : ModuleCat.{u} R) : Prop :=
  Module.Finite R G ∧ ∀ X : ModuleCat.{u} R, Module.Finite R X →
    ∃ (n : ℕ) (i : X →ₗ[R] (Fin n → G)) (p : (Fin n → G) →ₗ[R] X),
      ∀ x, p (i x) = x

/-- Each finite module is a quotient of some finite sum of M and embeds
into a possibly different finite sum of M. -/
def IsGeneratorCogenerator (M : ModuleCat.{u} R) : Prop :=
  Module.Finite R M ∧ ∀ X : ModuleCat.{u} R, Module.Finite R X →
    (∃ (n : ℕ) (q : (Fin n → M) →ₗ[R] X), Function.Surjective q) ∧
    (∃ (n : ℕ) (i : X →ₗ[R] (Fin n → M)), Function.Injective i)

def RepresentationDimensionGT4 (A : Type u) [Ring A] : Prop :=
  ∀ M : ModuleCat.{u} A, IsGeneratorCogenerator M →
    ∃ X : ModuleCat.{u} (Module.End A M)ᵐᵒᵖ,
      ¬ CategoryTheory.HasProjectiveDimensionLE X 4

/-- Does some Auslander algebra have representation dimension greater than four? -/
theorem main :
    ∃ (K : Type u) (_ : CommRing K) (_ : IsArtinianRing K)
      (A : Type u) (_ : Ring A) (_ : Algebra K A) (_ : Module.Finite K A)
      (G : ModuleCat.{u} A), IsAdditiveGenerator G ∧
        RepresentationDimensionGT4 (Module.End A G)ᵐᵒᵖ := by
  sorry

end OMA.S_mo_286708
