import OMAReductions.R_LovaszConjecture_lovasz_conjecture_variants_dense_R1

/-!
# Attempt for `LovaszConjecture.lovasz_conjecture.variants.dense.R1.H1`

UNVERIFIED locally (local Lean is disabled on this Windows ARM64 host); kernel
check would have to happen in CI.

The pinned target `H1` is the Hamiltonian-cycle theorem of Christofides,
Hladky and Mathe, J. Combin. Theory Ser. B 109 (2014), Theorem 2: for every
`ε > 0` there is `n₀` such that every connected vertex-transitive graph on
`n ≥ n₀` vertices with minimum degree at least `ε * n` has a Hamiltonian
cycle. That is a published research theorem of dense graph theory; it is not
formalized at the pin and there is no proof of it in Mathlib. See `notes.md`
for the full analysis and for the remaining goal.

This file records the fragments of `H1` that are provable at the pin:

* `degree_eq_of_isVertexTransitive`: a vertex-transitive graph has the same
  degree at every vertex (regularity, used by any dense-Hamiltonicity proof).
* `h1_vacuous`: for `1 ≤ ε` the statement holds with `n₀ = 0`, because
  `G.minDegree < Fintype.card V` always.
* `solution_of_isHamiltonian`: `H1` follows from the `SimpleGraph.IsHamiltonian`
  formulation of the Christofides-Hladky-Mathe theorem.

None of these fragments discharges the target; the dense case `0 < ε < 1` is
exactly the unformalized CHM theorem.
-/

open SimpleGraph

namespace OMA

/-- Vertex-transitive graphs are regular: any two vertices have the same degree. -/
theorem degree_eq_of_isVertexTransitive {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : LovaszConjecture.IsVertexTransitive G) (u v : V) :
    G.degree u = G.degree v := by
  obtain ⟨φ, hφ⟩ := h u v
  rw [← hφ]
  exact (SimpleGraph.Iso.degree_eq φ u).symm

/-- For `1 ≤ ε` the min-degree hypothesis is contradictory: a nonempty finite
simple graph has `G.minDegree < Fintype.card V`. -/
theorem h1_vacuous (ε : ℝ) (hε : 1 ≤ ε) :
    ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], n₀ ≤ Fintype.card V →
      G.Connected → LovaszConjecture.IsVertexTransitive G →
      ε * Fintype.card V ≤ G.minDegree →
      ∃ (v : V) (c : G.Walk v v), c.IsHamiltonianCycle := by
  refine ⟨0, ?_⟩
  intro V _ _ G _ _ hconn _ hdeg
  haveI : Nonempty V := hconn.nonempty
  have hlt : (G.minDegree : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast G.minDegree_lt_card
  have hle : (Fintype.card V : ℝ) ≤ (G.minDegree : ℝ) := by
    have h0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := by positivity
    calc (Fintype.card V : ℝ) = 1 * (Fintype.card V : ℝ) := (one_mul _).symm
      _ ≤ ε * (Fintype.card V : ℝ) := mul_le_mul_of_nonneg_right hε h0
      _ ≤ (G.minDegree : ℝ) := hdeg
  exact absurd hle (not_le.mpr hlt)

/-- `H1` follows from the `SimpleGraph.IsHamiltonian` formulation of the CHM
theorem (same hypotheses, conclusion `G.IsHamiltonian`). -/
theorem solution_of_isHamiltonian
    (hCHM : ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], n₀ ≤ Fintype.card V →
      G.Connected → LovaszConjecture.IsVertexTransitive G →
      ε * Fintype.card V ≤ G.minDegree → G.IsHamiltonian) :
    type_of% @OMA.R_LovaszConjecture_lovasz_conjecture_variants_dense_R1.H1 := by
  intro ε hε
  obtain ⟨n₀, h⟩ := hCHM ε hε
  refine ⟨max n₀ 2, ?_⟩
  intro V _ _ G _ hn hconn htrans hdeg
  have hne1 : Fintype.card V ≠ 1 := by
    have h2 : 2 ≤ Fintype.card V := le_trans (le_max_right _ _) hn
    omega
  have hH : G.IsHamiltonian :=
    h G (le_trans (le_max_left _ _) hn) hconn htrans hdeg
  unfold SimpleGraph.IsHamiltonian at hH
  exact hH hne1

end OMA
