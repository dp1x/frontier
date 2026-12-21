import Mathlib

/-!
# The adjacency matrix of a simple graph: symmetric, zero diagonal, ones on edges

Source: https://mathoverflow.net/questions/153994
Credit: @vince-gonzalez

The post asks for an effective description of the graphs whose conventional adjacency matrix has
exactly one eigenvalue greater than $2$, all others being at most $2$, ideally a classification like
the list of Dynkin diagrams.

Formalized here is the structure of the object the question is about, for a finite simple graph: its
adjacency matrix is symmetric, which is why its spectrum is real and the question of counting
eigenvalues above a threshold makes sense at all; its diagonal vanishes, since a simple graph has no
loops; and it takes the value one exactly on edges.

NOT captured: the spectral condition itself, the eigenvalue threshold $2$, and the classification
the post asks for.
-/

namespace OMA.S_mo_153994

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (G.adjMatrix ℝ).IsSymm ∧ (∀ v : V, G.adjMatrix ℝ v v = 0) ∧
      (∀ u v : V, G.Adj u v → G.adjMatrix ℝ u v = 1) := by
  sorry

end OMA.S_mo_153994
