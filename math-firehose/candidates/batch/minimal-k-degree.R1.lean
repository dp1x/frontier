import OMAStatements.S_minimal_k_degree

/-!
# Reduction of minimal-k-degree to optimality and degree minimality

Separates the target into two distinct claims:
* H1: existence of an optimal prefix-free Turing decoder U (the classical
  universal prefix-free machine theorem, Li and Vitanyi, Theorem 2.1.1);
* H2: for every optimal prefix-free decoder U, existence of a minimal
  non-computable K-degree x (arXiv:2611.38265, Section 2, Question L15).

Because any two optimal decoders yield the same preorder LeK up to additive
constants, H2 holds for all optimal U iff it holds for one.
-/

namespace OMA.R_minimal_k_degree_R1

open OMA.S_minimal_k_degree

/-- Existence of an optimal prefix-free decoder (Li and Vitanyi, Thm. 2.1.1). -/
def H1 : Prop :=
  ∃ U : Decoder, Optimal U

/-- Every optimal prefix-free decoder admits a minimal non-trivial K-degree
(arXiv:2611.38265, Question L15). -/
def H2 : Prop :=
  ∀ U : Decoder, Optimal U →
    ∃ x : ℕ → Bool,
      ¬ LeK U x (fun _ => false) ∧
      ∀ y, LeK U y x → LeK U y (fun _ => false) ∨ LeK U x y

theorem main : H1 → H2 → type_of% @OMA.S_minimal_k_degree.main := by
  intro h1 h2
  obtain ⟨U, hU⟩ := h1
  exact ⟨U, hU, h2 U hU⟩

end OMA.R_minimal_k_degree_R1
