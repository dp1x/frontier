import FormalConjectures.ErdosProblems.23

/-!
# Reduction for `Erdos23.erdos_23.variants.n5`

Target: every triangle-free graph on `25` vertices has a bipartite subgraph obtained
by deleting at most `25` edges.

Two obligations are isolated.

* `H1` is the elementary sparse range, stated for an arbitrary finite vertex type.
  For a graph with at most `50` edges, a random cut leaves at most `25` edges
  monochromatic in expectation, so some cut deletes at most `25` edges.  This needs
  no extremal input.
* `H2` is the remaining dense range `50 < |E(G)|` on `Fin 25`.  This is a proper
  special case of the target; it is where the cited Balogh-Clemen-Lidicky and
  McKay extremal input is needed.

`main` only splits on `|E(G)| <= 50`; it does not restate or weaken either
obligation.

UNVERIFIED: no local Lean on this host; the kernel check happens only in CI.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5.R1

open scoped Classical in
/-- Sparse general range: at most `50` edges on any finite vertex type. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.edgeFinset.card ≤ 50 →
    ∃ (H : SimpleGraph V), H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25

open scoped Classical in
/-- Dense range on `Fin 25`: more than `50` edges. -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 → 50 < G.edgeFinset.card →
    ∃ (H : SimpleGraph (Fin 25)), H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25

theorem main : H1 → H2 → type_of% @Erdos23.erdos_23.variants.n5 := by
  intro h1 h2 G hG
  classical
  by_cases hsparse : G.edgeFinset.card ≤ 50
  · exact h1 (V := Fin 25) G hsparse
  · exact h2 G hG (by omega)

end OMA.R_Erdos23_erdos_23_variants_n5.R1
