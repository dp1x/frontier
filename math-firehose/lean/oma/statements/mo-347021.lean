import Mathlib

/-!
# Root discriminants in infinite p-adic Lie extensions

Source: https://mathoverflow.net/questions/347021

The question asks whether every infinite p-adic Lie extension of a number
field is asymptotically bad. Its Galois group has the Krull topology and
an analytic Lie group structure over the p-adic field.
-/

namespace OMA.S_mo_347021

open Filter
open scoped ContDiff Manifold

noncomputable def rootDiscriminant (K : Type) [Field K] [NumberField K] : ℝ :=
  Real.rpow |(NumberField.discr K : ℝ)| (1 / (Module.finrank ℚ K : ℝ))

theorem main :
    ∀ (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L]
      [IsGalois K L] (p d : ℕ) [Fact p.Prime]
      [ChartedSpace (Fin d → ℚ_[p]) (L ≃ₐ[K] L)],
      IsManifold (𝓘(ℚ_[p], Fin d → ℚ_[p])) ω (L ≃ₐ[K] L) →
      LieGroup (𝓘(ℚ_[p], Fin d → ℚ_[p])) ω (L ≃ₐ[K] L) →
      ¬ FiniteDimensional K L →
      ∃ (F : ℕ → IntermediateField K L) (h : ∀ n, NumberField (F n)),
        Function.Injective F ∧
          Tendsto (fun n : ℕ => by
            letI : NumberField (F n) := h n
            exact rootDiscriminant (F n)) atTop atTop := by
  sorry

end OMA.S_mo_347021
