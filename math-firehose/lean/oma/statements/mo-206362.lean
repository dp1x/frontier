import Mathlib

/-!
The answer to the second question is Douady's theorem: the absolute Galois group of the complex rational function field is free profinite on a basis indexed by the complex numbers. The basis is characterized by its finite-group universal property.

Source: https://mathoverflow.net/questions/206362
Reference: https://msp.org/pjm/2000/196-2/pjm-v196-n2-p12-p.pdf
-/

namespace OMA.S_mo_206362

abbrev RationalFunctions := RatFunc ℂ
abbrev GaloisGroup := AlgebraicClosure RationalFunctions ≃ₐ[RationalFunctions]
  AlgebraicClosure RationalFunctions

theorem main :
    ∃ generators : ℂ → GaloisGroup, Function.Injective generators ∧
      Filter.Tendsto generators Filter.cofinite (nhds 1) ∧
      (Subgroup.closure (Set.range generators)).topologicalClosure = ⊤ ∧
      ∀ (H : Type) [Group H] [Finite H] (values : ℂ → H),
        {z : ℂ | values z ≠ 1}.Finite →
        ∃! extend : GaloisGroup →* H,
          IsOpen (extend.ker : Set GaloisGroup) ∧ ∀ z : ℂ, extend (generators z) = values z := by
  sorry

end OMA.S_mo_206362
