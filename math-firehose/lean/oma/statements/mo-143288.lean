import Mathlib

/-!
# The graph Laplacian: positive semidefinite, with the constant vector in its kernel

Source: https://mathoverflow.net/questions/143288
Credit: @vince-gonzalez

The post asks for a preconditioner to compute the eigenvector of the second smallest eigenvalue of a
very large graph Laplacian $L = D - SBS^{\intercal}$, exploiting sparsity so that $Lv$ can be formed
quickly.

Formalized here are the two structural facts about a graph Laplacian that make that problem what it
is: the Laplacian of a finite simple graph is positive semidefinite, so all of its eigenvalues are
non-negative, and the all-ones vector lies in its kernel, so zero is always an eigenvalue. Together
these say the smallest eigenvalue is zero with the constant vector as eigenvector, which is exactly
why the post is after the SECOND smallest one.

NOT captured: the numerical question the post asks, namely the choice of preconditioner and the
Arnoldi/ARPACK iteration, the particular factorization $L = D - SBS^{\intercal}$, and the sparsity
counts.
-/

namespace OMA.S_mo_143288

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (G.lapMatrix ℝ).PosSemidef ∧ (G.lapMatrix ℝ).mulVec (fun _ => 1) = 0 := by
  sorry

end OMA.S_mo_143288
