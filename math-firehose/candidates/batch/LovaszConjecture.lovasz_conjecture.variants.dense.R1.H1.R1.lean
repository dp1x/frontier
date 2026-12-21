import OMAReductions.R_LovaszConjecture_lovasz_conjecture_variants_dense_R1

/-- Reduction LovaszConjecture.lovasz_conjecture.variants.dense.R1.H1.R1 of step
LovaszConjecture.lovasz_conjecture.variants.dense.R1.H1 -/

/-!
# Splitting the Christofides-Hladký-Máthé theorem at Dirac's threshold

The step is the Christofides-Hladký-Máthé theorem: for every `ε > 0` there is `n₀`
such that every connected vertex-transitive graph on `n ≥ n₀` vertices with
minimum degree at least `ε n` has a Hamiltonian cycle.

The minimum-density threshold `1/2` is Dirac's: a graph on `n ≥ 3` vertices with
minimum degree at least `n/2` has a Hamiltonian cycle, with no vertex-transitivity
needed. So the step splits into

* `H1`: the `ε ≥ 1/2` regime, where Dirac's theorem is the classical input;
* `H2`: the `0 < ε < 1/2` regime, which is where the actual density theorem of
  Christofides, Hladký and Máthé is needed.

Both halves are the parent statement with one extra hypothesis on `ε`, hence
strictly weaker, and neither mentions the other, the step, or `main`.
-/

namespace OMA.R_LovaszConjecture_lovasz_conjecture_variants_dense_R1_H1_R1

open SimpleGraph

/-- The dense regime `ε ≥ 1/2` (Dirac's threshold). -/
def H1 : Prop := ∀ ε : ℝ, 0 < ε → 1 / 2 ≤ ε → ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], n₀ ≤ Fintype.card V →
    G.Connected → LovaszConjecture.IsVertexTransitive G → ε * Fintype.card V ≤ G.minDegree →
    ∃ (v : V) (c : G.Walk v v), c.IsHamiltonianCycle

/-- The intermediate regime `0 < ε < 1/2` (the content of CHM). -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], n₀ ≤ Fintype.card V →
    G.Connected → LovaszConjecture.IsVertexTransitive G → ε * Fintype.card V ≤ G.minDegree →
    ∃ (v : V) (c : G.Walk v v), c.IsHamiltonianCycle

theorem main : H1 → H2 → OMA.R_LovaszConjecture_lovasz_conjecture_variants_dense_R1.H1 := by
  intro h1 h2 ε hε
  by_cases h : (1 / 2 : ℝ) ≤ ε
  · exact h1 ε hε h
  · exact h2 ε hε (by linarith)

end OMA.R_LovaszConjecture_lovasz_conjecture_variants_dense_R1_H1_R1
