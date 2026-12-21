import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Computability.Partrec
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Encoding halting-probability bits by a three-variable polynomial

MathOverflow 325539 asks for a polynomial of total degree at most four
whose fibers have infinitely many integer points exactly at the zero
bits of a universal prefix-free machine's halting probability. This
states the infinite-solutions variant. The first fractional bit is
indexed by one.

A machine is a partial recursive function on finite binary strings.
Universality uses an effective enumeration of prefix-free machines and
computable, prefix-free compiler codes. The halting probability sums the
weights of the halting programs, with each weight equal to one half raised
to the length of the program.

https://mathoverflow.net/questions/325539
https://www.cs.auckland.ac.nz/~cristian/vienna.html
https://arxiv.org/abs/2111.01472

Formalized by Codex for Alienchisel.
-/

namespace OMA.S_mo_325539

abbrev BinaryMachine := List Bool → Part (List Bool)

def HasPrefixFreeDomain (machine : BinaryMachine) : Prop :=
  ∀ p q : List Bool, (machine p).Dom → (machine q).Dom → List.IsPrefix p q → p = q

def IsUniversalPrefixFree (machine : BinaryMachine) : Prop :=
  Partrec machine ∧ HasPrefixFreeDomain machine ∧
    ∃ (machines : ℕ → BinaryMachine) (compiler : ℕ → List Bool),
      Partrec (fun input : ℕ × List Bool => machines input.1 input.2) ∧
      (∀ i, HasPrefixFreeDomain (machines i)) ∧
      (∀ other : BinaryMachine, Partrec other → HasPrefixFreeDomain other →
        ∃ i, machines i = other) ∧
      Computable compiler ∧
      (∀ i j, List.IsPrefix (compiler i) (compiler j) → i = j) ∧
      ∀ i program, machine (compiler i ++ program) = machines i program

noncomputable def haltingProbability (machine : BinaryMachine) : ℝ := by
  classical
  exact ∑' program : List Bool,
    if (machine program).Dom then (1 / 2 : ℝ) ^ program.length else 0

def HasZeroBit (ω : ℝ) (k : ℕ) : Prop :=
  Int.floor ((2 : ℝ) ^ k * ω) % 2 = 0

theorem main :
    ∃ (P : MvPolynomial (Fin 3) ℤ) (machine : BinaryMachine),
      P.totalDegree ≤ 4 ∧ IsUniversalPrefixFree machine ∧
        ∀ k : ℕ, 0 < k →
          (HasZeroBit (haltingProbability machine) k ↔
            Set.Infinite {x : Fin 3 → ℤ | MvPolynomial.eval x P = (k : ℤ)}) := by
  sorry

end OMA.S_mo_325539
