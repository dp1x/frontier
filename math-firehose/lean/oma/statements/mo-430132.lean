import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

/-!
# NP-completeness of an orthogonal polygon with a prescribed crossing count

MathOverflow 430132 asks whether a cyclic sequence of left and right turns
can be realized by a closed orthogonal polygon with exactly a given number
of crossings. We state its NP-completeness question.

The input includes the turn at every vertex. The polygon has distinct
vertices, and any intersection of nonadjacent edges is a proper crossing.
Coordinate ranks preserve the turns and intersections, so n vertices can
be placed on an n-by-n integer grid. The input encodes the turn sequence
and the crossing count in binary. NP and many-one reductions use
polynomial-time finite-alphabet Turing machines.

https://mathoverflow.net/questions/430132/is-orthogonal-polygon-with-crossings-count-np-complete
https://www.science.smith.edu/~jorourke/Papers/Pops.pdf

Formalized by Codex for Alienchisel.
-/

namespace OMA.S_mo_430132

abbrev GridPoint (n : ℕ) := Fin n × Fin n

def nextVertex {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def IsAxisAlignedSide {n : ℕ} (p q : GridPoint n) : Prop :=
  (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.2 = q.2 ∧ p.1 ≠ q.1)

def signedTurn {n : ℕ} (p q r : GridPoint n) : ℤ :=
  ((q.1.val : ℤ) - p.1.val) * ((r.2.val : ℤ) - q.2.val) -
    ((q.2.val : ℤ) - p.2.val) * ((r.1.val : ℤ) - q.1.val)

def InOpenInterval {n : ℕ} (x a b : Fin n) : Prop :=
  min a b < x ∧ x < max a b

def LiesOnSide {n : ℕ} (x p q : GridPoint n) : Prop :=
  min p.1 q.1 ≤ x.1 ∧ x.1 ≤ max p.1 q.1 ∧
  min p.2 q.2 ≤ x.2 ∧ x.2 ≤ max p.2 q.2

def IsProperCrossing {n : ℕ} (p q r s : GridPoint n) : Prop :=
  (p.1 = q.1 ∧ r.2 = s.2 ∧
    InOpenInterval p.1 r.1 s.1 ∧ InOpenInterval r.2 p.2 q.2) ∨
  (p.2 = q.2 ∧ r.1 = s.1 ∧
    InOpenInterval r.1 p.1 q.1 ∧ InOpenInterval p.2 r.2 s.2)

def IsPolygonRealization (turns : List Bool)
    (vertex : Fin turns.length → GridPoint turns.length) : Prop :=
  Function.Injective vertex ∧
  (∀ i, IsAxisAlignedSide (vertex i) (vertex (nextVertex i))) ∧
  (∀ i,
    let j := nextVertex i
    let turn := signedTurn (vertex i) (vertex j) (vertex (nextVertex j))
    if turns.get j then 0 < turn else turn < 0) ∧
  ∀ i j, i ≠ j → nextVertex i ≠ j → nextVertex j ≠ i →
    (∃ p, LiesOnSide p (vertex i) (vertex (nextVertex i)) ∧
      LiesOnSide p (vertex j) (vertex (nextVertex j))) →
    IsProperCrossing (vertex i) (vertex (nextVertex i)) (vertex j) (vertex (nextVertex j))

noncomputable def crossingCount {n : ℕ} (vertex : Fin n → GridPoint n) : ℕ := by
  classical
  exact (Finset.univ.filter fun ij : Fin n × Fin n =>
    ij.1 < ij.2 ∧ IsProperCrossing
      (vertex ij.1) (vertex (nextVertex ij.1)) (vertex ij.2) (vertex (nextVertex ij.2))).card

abbrev Word := List Bool
abbrev Language := Set Word

/-- Each bit of the first word is introduced by a one. A zero ends that word. -/
def encodePair (input : Word × Word) : Word :=
  input.1.flatMap (fun bit => [true, bit]) ++ (false :: input.2)

def crossingLanguage : Language :=
  {word | ∃ (turns : Word) (N : ℕ),
    word = encodePair (turns, Computability.encodingNatBool.encode N) ∧
    4 ≤ turns.length ∧
    ∃ vertex : Fin turns.length → GridPoint turns.length,
      IsPolygonRealization turns vertex ∧ crossingCount vertex = N}

def IsPolynomialTime {α β : Type} (encodeIn : α → Word) (encodeOut : β → Word)
    (f : α → β) : Prop :=
  ∃ witness : Turing.TM2ComputableInPolyTime encodeIn encodeOut f,
    ∀ tape : witness.tm.K, Finite (witness.tm.Γ tape)

def InNP (L : Language) : Prop :=
  ∃ (verify : Word × Word → Bool) (bound : Polynomial ℕ),
    IsPolynomialTime encodePair (fun bit => [bit]) verify ∧
    ∀ x : Word, x ∈ L ↔
      ∃ certificate : Word, certificate.length ≤ bound.eval x.length ∧
        verify (x, certificate) = true

def Reduces (L M : Language) : Prop :=
  ∃ f : Word → Word, IsPolynomialTime id id f ∧
    ∀ word : Word, word ∈ L ↔ f word ∈ M

theorem main :
    InNP crossingLanguage ∧ ∀ L : Language, InNP L → Reduces L crossingLanguage := by
  sorry

end OMA.S_mo_430132
