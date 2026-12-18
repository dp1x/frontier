import FormalConjectures.ErdosProblems.«67»

/- Erdős 67, complex variant: unverified candidate.

The target is the Erdős discrepancy problem for unit-circle-valued
sequences: for every `C > 0` there are `d ≥ 1` and `m ≥ 1` with
`‖∑ k ∈ Icc 1 m, f (k * d)‖ > C`.

Only the easy case `C < 1` is proved here (take `d = m = 1`: a single term
has norm one). For `C ≥ 1` the statement is the full Erdős discrepancy
theorem (Tao, Discrete Analysis 2016), which is not formalized in Mathlib.
This candidate deliberately leaves that goal open instead of axiomatizing
it or reusing the `sorry`-backed upstream declaration.

This file has NOT been compiled. It is expected to fail verification.
-/

namespace OMA

theorem solution : type_of% @Erdos67.erdos_67.variants.complex := by
  intro f C hC
  rcases lt_or_ge C 1 with hC1 | hC1
  · -- Easy case: the single term `f 1` already has norm `1`.
    refine ⟨1, le_rfl, 1, le_rfl, ?_⟩
    have h1 : ‖(f 1).1‖ = 1 := by
      have hmem : dist (f 1).1 (0 : ℂ) = 1 := Metric.mem_sphere.mp (f 1).2
      rwa [dist_eq_norm, sub_zero] at hmem
    have hsum : (∑ k ∈ Finset.Icc 1 1, (f (k * 1)).1) = (f 1).1 := by simp
    calc C < 1 := hC1
      _ = ‖(f 1).1‖ := h1.symm
      _ = ‖∑ k ∈ Finset.Icc 1 1, (f (k * 1)).1‖ := by rw [hsum]
  · -- Hard case `1 ≤ C`: the full Erdős discrepancy theorem for `S¹`-valued
    -- sequences is needed; it is not available in Mathlib, so the goal is left
    -- open on purpose rather than faked.
    skip

end OMA
