import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Int.Basic

/-!
Source: https://mathoverflow.net/questions/92966

The quotient map is supplied as a computable coset label q. Its fibers are
the translates of the finite-index lattice. Grow connected partial
transversals by crossing a unit edge into an unused coset. Re-rooting a
finished set at every one of its vertices gives a finite translation-class
key, so that taking an image removes both growth-order and translation
duplicates. Connectivity is expressed by the edge-cut criterion.
-/
namespace OMA.S_mo_92966

abbrev Point (n : ℕ) := Fin n → ℤ

def steps (n : ℕ) : Finset (Point n) :=
  Finset.univ.biUnion fun i : Fin n =>
    let e : Point n := fun j => if j = i then 1 else 0
    {e, -e}

def connected {n : ℕ} (S : Finset (Point n)) : Prop :=
  ∀ A : Finset (Point n), A.Nonempty → A ⊂ S →
    ∃ x ∈ A, ∃ d ∈ steps n, x + d ∈ S ∧ x + d ∉ A

def grow {n : ℕ} {Q : Type} [DecidableEq Q] (q : Point n → Q) :
    ℕ → Finset (Finset (Point n))
  | 0 => {{0}}
  | k + 1 => (grow q k).biUnion fun A => A.biUnion fun x =>
      ((steps n).filter fun d => q (x + d) ∉ A.image q).image fun d => insert (x + d) A

def key {n : ℕ} (S : Finset (Point n)) : Finset (Finset (Point n)) :=
  S.image fun a => S.image fun x => x - a

def enumerate {n : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] (q : Point n → Q) :=
  (grow q (Fintype.card Q - 1)).image key

theorem main : (∀ (n : ℕ) (Q : Type) [Fintype Q] [DecidableEq Q]
    (q : Point n → Q) (S : Finset (Point n)),
      S ∈ grow q (Fintype.card Q - 1) ↔
        0 ∈ S ∧ connected S ∧ Set.InjOn q (S : Set (Point n)) ∧
          S.image q = Finset.univ) ∧
    (∀ (n : ℕ) (S T : Finset (Point n)), S.Nonempty → T.Nonempty →
      (key S = key T ↔ ∃ a : Point n, T = S.image fun x => x + a)) := by
  sorry

end OMA.S_mo_92966
