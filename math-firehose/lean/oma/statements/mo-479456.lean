import Mathlib

/-!
Source: https://mathoverflow.net/questions/479456

Does a polynomial-time nondeterministic Turing machine exist whose language has no
deterministic decider within a constant multiple of its running-time bound? Both
machines use the usual finite-state multitape model with a binary input alphabet.
A step reads, writes and moves one head on each tape. All branches obey the time bound.
-/

namespace OMA.S_mo_479456

abbrev Symbol := Option Bool
abbrev Tapes (t : ℕ) := Fin (t + 1)

structure Instruction (q t : ℕ) where
  next : Fin q
  write : Tapes t → Symbol
  shift : Tapes t → Fin 3

structure Machine (q t : ℕ) where
  start : Fin q
  accepting : Fin q → Prop
  instructions : Fin q → (Tapes t → Symbol) → Finset (Instruction q t)

structure Configuration (q t : ℕ) where
  state : Fin q
  head : Tapes t → ℤ
  contents : Tapes t → ℤ → Symbol

def initial {q t : ℕ} (M : Machine q t) (w : List Bool) : Configuration q t where
  state := M.start
  head := fun _ => 0
  contents := fun i j => if i.val = 0 ∧ 0 ≤ j then w[j.toNat]? else none

def choices {q t : ℕ} (M : Machine q t) (c : Configuration q t) : Finset (Instruction q t) :=
  M.instructions c.state (fun i => c.contents i (c.head i))

def step {q t : ℕ} (c : Configuration q t) (a : Instruction q t) : Configuration q t where
  state := a.next
  head := fun i => c.head i + ((a.shift i).val : ℤ) - 1
  contents := fun i j => if j = c.head i then a.write i else c.contents i j

def IsRun {q t : ℕ} (M : Machine q t) (w : List Bool) (n : ℕ)
    (c : Fin (n + 1) → Configuration q t) : Prop :=
  c 0 = initial M w ∧ ∀ i : Fin n, ∃ a ∈ choices M (c i.castSucc), c i.succ = step (c i.castSucc) a

def Accepts {q t : ℕ} (M : Machine q t) (w : List Bool) : Prop :=
  ∃ (n : ℕ) (c : Fin (n + 1) → Configuration q t), IsRun M w n c ∧
    choices M (c (Fin.last n)) = ∅ ∧ M.accepting (c (Fin.last n)).state

def RunsWithin {q t : ℕ} (M : Machine q t) (T : ℕ → ℕ) : Prop :=
  ∀ w : List Bool, ¬ ∃ c : Fin (T w.length + 1 + 1) → Configuration q t, IsRun M w (T w.length + 1) c

theorem main :
    ∃ (q t : ℕ) (N : Machine q t) (T : ℕ → ℕ),
      (∃ C k : ℕ, ∀ n, T n ≤ C * (n + 1) ^ k) ∧ RunsWithin N T ∧
      ∀ (q' t' : ℕ) (D : Machine q' t'),
        (∀ s a, (D.instructions s a).card ≤ 1) →
        (∀ w, Accepts D w ↔ Accepts N w) →
        ∀ C : ℕ, ¬ RunsWithin D (fun n => C * T n) := by
  sorry

end OMA.S_mo_479456
