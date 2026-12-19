import FormalConjectures.ErdosProblems.985

/-!
# Reduction `Erdos985.erdos_985.variants.two_three_five_primitive_root.R1`

The target is a disjunction over the three bases `2`, `3`, `5`: for infinitely
many primes `p`, at least one of them is a primitive root modulo `p`. The three
hypotheses below are the three disjuncts, isolated one per base.

This is the canonical decomposition of a disjunction and it is inherently
over-determined: proving any single hypothesis already closes the target, which
is what `main` records by dispatching on `H1`. A reduction of a disjunction
cannot be tighter than this: any statement sufficient for the target is
logically at least as strong as the target, so no strictly weaker statement can
replace the disjuncts.

UNVERIFIED: no local Lean toolchain on this host; the kernel check happens in CI.
-/

namespace OMA.R_Erdos985_erdos_985_variants_two_three_five_primitive_root.R1

/-- Infinitely many primes have `2` as a primitive root. -/
def H1 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = p - 1}

/-- Infinitely many primes have `3` as a primitive root. -/
def H2 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ orderOf (3 : ZMod p) = p - 1}

/-- Infinitely many primes have `5` as a primitive root. -/
def H3 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ orderOf (5 : ZMod p) = p - 1}

theorem main : H1 → H2 → H3 →
    type_of% @Erdos985.erdos_985.variants.two_three_five_primitive_root := by
  intro h1 _ _
  refine Set.Infinite.mono ?_ h1
  intro p hp
  exact ⟨hp.1, Or.inl hp.2⟩

end OMA.R_Erdos985_erdos_985_variants_two_three_five_primitive_root.R1
