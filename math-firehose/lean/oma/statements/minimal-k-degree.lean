import Mathlib.Computability.Partrec

/-!
# Is there a minimal K-degree?

Source: https://arxiv.org/abs/2611.38265 (Section 2 and question L15)
Credit: @huynd2210
-/

namespace OMA.S_minimal_k_degree

abbrev Bits := List Bool
abbrev Decoder := Bits → Part Bits

/-- A partial computable decoder whose halting programs form a prefix-free set. -/
def PrefixMachine (M : Decoder) : Prop :=
  Partrec M ∧ ∀ p q : Bits, p <+: q → (M p).Dom → (M q).Dom → p = q

/-- The extra description length can depend on the simulated machine only. -/
def Optimal (U : Decoder) : Prop :=
  PrefixMachine U ∧ (∀ s : Bits, ∃ p, s ∈ U p) ∧
    ∀ M : Decoder, PrefixMachine M → ∃ c : ℕ, ∀ s p : Bits,
      s ∈ M p → ∃ q, s ∈ U q ∧ q.length ≤ p.length + c

def initial (x : ℕ → Bool) (n : ℕ) : Bits :=
  (List.range n).map x

/-- For an optimal U this says K(x restricted to n) ≤ K(y restricted to n) + d
for all n. It suffices to test a shortest p, since the same q works for longer p. -/
def LeK (U : Decoder) (x y : ℕ → Bool) : Prop :=
  ∃ d : ℕ, ∀ (n : ℕ) (p : Bits), initial y n ∈ U p →
    ∃ q, initial x n ∈ U q ∧ q.length ≤ p.length + d

/-- Any two optimal machines simulate each other with constant overhead, so the
choice of optimal machine does not change the preorder. -/
theorem main :
    ∃ U : Decoder, Optimal U ∧ ∃ x : ℕ → Bool,
      ¬ LeK U x (fun _ => false) ∧
      ∀ y, LeK U y x → LeK U y (fun _ => false) ∨ LeK U x y := by
  sorry

end OMA.S_minimal_k_degree
