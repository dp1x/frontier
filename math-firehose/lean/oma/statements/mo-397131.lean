import Mathlib.Data.Set.Basic

/-!
# "Matryoshka" sets and the Axiom of Choice

Source: https://mathoverflow.net/questions/397131 (question body, unanswered).
Credit: @yhay81

The question introduces the statement `(Mat_1)` in `ZF`: there exists a set `A` and a sequence
of subsets `α : ℕ → Set A` such that `α (n + 1) ⊆ α n` for all `n` and there is no injection
`α n → α (n + 1)` for any `n`. The question notes that `(Mat_1)` is incompatible with the Axiom
of Choice because the cardinals `|α n|` would form an infinite strictly descending sequence of
cardinals.

We state `(Mat_1)` in Lean (where `Classical.choice` is available) and refute it via
`OMA.disproof`.

Not stated here: `(Mat_2)`, the `ZF` implication `(Mat_2) → (Mat_1)`, or the open question of
whether `(Mat_1)` and `(Mat_2)` are equivalent in `ZF`.
-/

namespace OMA.S_mo_397131

/-- The statement `(Mat_1)` (refuted in Lean/ZFC by `OMA.disproof`): there exists a type `A` and
a descending chain `α : ℕ → Set A` such that no `α n` injects into `α (n + 1)`. -/
theorem main :
    ∃ (A : Type) (α : ℕ → Set A),
      (∀ n : ℕ, α (n + 1) ⊆ α n) ∧
      (∀ n : ℕ, ¬ ∃ f : α n → α (n + 1), Function.Injective f) := by
  sorry

end OMA.S_mo_397131
