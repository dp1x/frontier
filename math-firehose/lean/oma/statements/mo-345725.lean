import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.Data.Real.Basic

/-!
MO 345725. A concrete task where fpqc goes strictly further: obtaining
a real scalar extension of a rational base locally on the base. Consider
the representable functor Spec ℝ over Spec ℚ. It acquires a section on
the singleton affine fpqc cover Spec ℝ. No nonempty affine of finite
type over ℚ even maps to Spec ℝ, so there cannot be an fppf cover
providing local sections: in a nonempty member take a nonempty affine
open of finite presentation over the point. Thus this example also
distinguishes the two notions of locally surjective morphism of sheaves.
-/

namespace OMA.S_mo_345725

theorem main : Module.FaithfullyFlat ℚ ℝ ∧ Nonempty (ℝ →ₐ[ℚ] ℝ) ∧
    ∀ (B : Type) [CommRing B] [Nontrivial B] [Algebra ℚ B] [Algebra.FiniteType ℚ B],
      ¬ Nonempty (ℝ →ₐ[ℚ] B) := by
  sorry

end OMA.S_mo_345725
