import Mathlib

/-!
# Is P vs NP solved? The conjectured separation P ≠ NP

Source: https://math.stackexchange.com/questions/380643/is-p-vs-np-problem-solved
Credit: @jeonbik

The source asks whether the P versus NP problem is solved. The
standard conjectured answer, stated here, is that it is not: there is
a language in NP that is not in P. Languages are sets of binary
strings. Membership in P means the characteristic function is computed
by a deterministic Turing machine in polynomial time, using Mathlib
Turing.TM2ComputableInPolyTime with the identity encoding of binary
strings and the singleton encoding of the Boolean answer. Membership
in NP means there is a polynomial-time computable verifier and a
polynomial bound on certificate length such that an input is in the
language exactly when some certificate within the bound makes the
verifier accept; the verifier input pair is encoded by concatenation,
so its length is the sum of the input and certificate lengths.

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mse_380643

/-- A language over the binary alphabet. -/
abbrev Language := Set (List Bool)

/-- The language is in P: its characteristic function is computable by
a deterministic Turing machine in polynomial time. -/
def InP (L : Language) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime id (fun b : Bool => [b])
    (fun x : List Bool => @decide (x ∈ L) (Classical.propDecidable _)))

/-- The language is in NP: yes-instances have certificates of
polynomially bounded length that a polynomial-time verifier accepts,
and no certificate makes the verifier accept a no-instance. -/
def InNP (L : Language) : Prop :=
  ∃ (bound : Polynomial ℕ) (verifier : List Bool × List Bool → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime
      (fun p : List Bool × List Bool => p.1 ++ p.2) (fun b : Bool => [b])
      verifier) ∧
    ∀ x : List Bool, x ∈ L ↔
      ∃ cert : List Bool, cert.length ≤ bound.eval x.length ∧
        verifier (x, cert) = true

/-- The P versus NP separation: some language in NP is not in P. -/
theorem main : ∃ L : Language, InNP L ∧ ¬ InP L := by
  sorry

end OMA.S_mse_380643
