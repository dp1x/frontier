import FormalConjectures.ErdosProblems.«138»

/-!
# Phase 9 salvo candidate for `Erdos138.erdos_138.variants.upper`

Target: Gowers' 2001 quantitative van der Waerden bound for two colours,
`W k ≤ 2 ^ (2 ^ (2 ^ 2 ^ 2 ^ (k + 9)))`, where
`W k = monoAPNumber 2 k = sInf (monoAP_guarantee_set 2 k)`.

Status: unverified candidate, deliberately incomplete. The remaining goal is
exactly Gowers' theorem. Mathlib has Hales-Jewett
(`Combinatorics.Line.exists_mono_in_high_dimension`) but no van der Waerden,
Szemeredi or density-increment upper bound, and the pinned formal-conjectures
closure contains no proof of this statement either. The only in-scope
declaration with the exact target type is the upstream statement itself,
which is still a stub upstream, so reusing it would be circular and would
fail the axiom gate.

The proof below performs the honest reduction: it suffices to show that the
bound belongs to the guarantee set. Everything after that is Gowers.
-/

open Erdos138

namespace OMA

theorem solution : type_of% @Erdos138.erdos_138.variants.upper := by
  intro k
  suffices h : 2 ^ (2 ^ (2 ^ 2 ^ 2 ^ (k + 9))) ∈ monoAP_guarantee_set 2 k by
    exact Nat.sInf_le h
  intro coloring

end OMA
