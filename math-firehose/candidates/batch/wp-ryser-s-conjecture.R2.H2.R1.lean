import OMAReductions.R_wp_ryser_s_conjecture_R2

/-- Reduction wp-ryser-s-conjecture.R2.H2.R1 of step wp-ryser-s-conjecture.R2.H2 -/

/-!
# Ryser's conjecture: the rank-2 case (König) split off

The step is the `|H| ≥ r` case of Ryser's conjecture for `r`-partite
`r`-uniform hypergraphs: a cover `T` and a matching `M` with
`|T| ≤ (r - 1) |M|`.

For `r = 2` the hypergraph is a bipartite graph and the claim is König's
theorem: maximum matching equals minimum vertex cover, so `|T| = |M|` works
with equality. That case is a classical theorem, and the remaining content of
Ryser's conjecture is `r ≥ 3`.

* `H1` is the parent statement specialised to `r = 2`;
* `H2` is the parent statement restricted to `r ≥ 3`.

Both are strictly weaker than the step, neither mentions the other, the step,
or `main`; `main` is the case distinction `r = 2` / `r ≠ 2`.
-/

namespace OMA.R_wp_ryser_s_conjecture_R2_H2_R1

/-- Rank 2: bipartite graphs (König's theorem territory). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (part : V → Fin 2)
    (H : Finset (Finset V)), 2 ≤ H.card →
    (∀ e ∈ H, ∀ i : Fin 2, ∃! v, v ∈ e ∧ part v = i) →
      ∃ T : Finset V, (∀ e ∈ H, (e ∩ T).Nonempty) ∧
        ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧ T.card ≤ (2 - 1) * M.card

/-- Rank at least 3: the remaining content of Ryser's conjecture. -/
def H2 : Prop :=
  ∀ (r : ℕ), 3 ≤ r → ∀ (V : Type) [Fintype V] [DecidableEq V] (part : V → Fin r)
    (H : Finset (Finset V)), r ≤ H.card →
    (∀ e ∈ H, ∀ i : Fin r, ∃! v, v ∈ e ∧ part v = i) →
      ∃ T : Finset V, (∀ e ∈ H, (e ∩ T).Nonempty) ∧
        ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧ T.card ≤ (r - 1) * M.card

theorem main : H1 → H2 → OMA.R_wp_ryser_s_conjecture_R2.H2 := by
  intro h1 h2 r hr V _ _ part H hcard hpart
  by_cases h2r : r = 2
  · subst h2r
    exact h1 V part H hcard hpart
  · exact h2 r (by omega) V part H hcard hpart

end OMA.R_wp_ryser_s_conjecture_R2_H2_R1
