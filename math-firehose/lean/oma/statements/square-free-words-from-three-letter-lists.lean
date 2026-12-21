import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card

/-!
# Do identical three-letter lists minimize the number of square-free words?

Source: Matthieu Rosenfeld, *Avoiding squares over words with lists of size three*,
Section 8, https://arxiv.org/html/2611.26768v1#S8.

A square is a contiguous block consisting of two consecutive copies of the same
nonempty word. For any sequence of three-element lists of allowed letters, Rosenfeld
conjectures that the number of compatible square-free words is at least the number
of ternary square-free words of the same length. Only the letters allowed at each
position are restricted; the lists can overlap in any way.
-/

namespace OMA.S_square_free_words_from_three_letter_lists

/-- In every pair of adjacent, equally long nonempty blocks, at least one
corresponding pair of letters differs. Positions are indexed from zero. -/
def SquareFree {α : Type} {n : ℕ} (w : Fin n → α) : Prop :=
  ∀ (start len : ℕ), 0 < len → (h : start + 2 * len ≤ n) →
    ∃ j : Fin len,
      w ⟨start + j.val, by omega⟩ ≠ w ⟨start + len + j.val, by omega⟩

/-- All words obtained by independently choosing a letter from the list at each
position, filtered to include only the square-free words. Each choice function
corresponds to exactly one compatible word. -/
noncomputable def listCount {α : Type} {n : ℕ} (L : Fin n → Finset α) : ℕ := by
  classical
  exact (Finset.univ.filter
    (fun w : (i : Fin n) → ↥(L i) => SquareFree (fun i => (w i).val))).card

/-- The number of square-free words on a fixed alphabet of three letters. -/
noncomputable def ternaryCount (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w : Fin n → Fin 3 => SquareFree w)).card

theorem main :
    ∀ (n : ℕ), 1 ≤ n → ∀ (α : Type) (L : Fin n → Finset α),
      (∀ i, (L i).card = 3) → ternaryCount n ≤ listCount L := by
  sorry

end OMA.S_square_free_words_from_three_letter_lists
