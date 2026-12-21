import Mathlib

/-!
# The space of square-integrable functions is complete

Source: https://mathoverflow.net/questions/11865
Credit: @vince-gonzalez

The post asks about direct integrals of a measurable field of Hilbert spaces and which fields of
operators act on them.

Formalized here is the completeness of the simplest direct integral, the one with constant fibre:
the space of square-integrable complex functions on a measure space is complete, hence a Hilbert
space. Completeness of the fibres is what makes the direct integral itself a Hilbert space.

NOT captured: measurable fields of Hilbert spaces, the direct integral construction, decomposable
and diagonalizable operators, and the questions the post asks about them.
-/

namespace OMA.S_mo_11865

theorem main : ∀ (α : Type) [MeasurableSpace α] (mu : MeasureTheory.Measure α),
    CompleteSpace (MeasureTheory.Lp ℂ 2 mu) := by
  sorry

end OMA.S_mo_11865
