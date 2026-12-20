import Mathlib

/-!
# The meaning of higher-order structure functions for $G$-structures (Riemannian vanishing premise in sub-question 6)

Source: https://mathoverflow.net/questions/495439 (Alex Bogatskiy, 30 May 2025)
Credit: @sobrien032

Sub-question 6 asks:
> If $H^{1,2}(\mathfrak g)$ is indeed the space of "unattainable curvatures", then if $H^{1,2}(\mathfrak g)=0$, I expect there to exist a connection with vanishing curvature $\kappa$, but this seems to contradict the example of Riemannian structures, where $H^{1,2}(\mathfrak{so}_n)=H^{0,2}(\mathfrak{so}_n^{(1)})=0$ yet there isn't necessarily a compatible locally flat connection. How is this contradiction resolved? Does it have anything to do with $S$?

Scope: narrower than the question. `main` states only the Riemannian premise $H^{1,2}(\mathfrak{so}_n)=0$ from sub-question 6 for every $n \ge 2$. Sub-questions 1–5, the tensor $S$, the comparison with $H^{0,2}(\mathfrak{so}_n^{(1)})$, and the geometric claims about connections are outside this statement.

`main` states that in every dimension at least two, every Riemannian Spencer cocycle of
bidegree $(1,2)$ is a coboundary.

Conventions and unfolding of items 2–3 of the question:
* $V=\mathbb R^n$ is `Fin n → ℝ`. Mathlib's `LieAlgebra.Orthogonal.so (Fin n) ℝ` represents
  the Lie algebra of the Riemannian structure group as skew-symmetric real matrices. Matrices
  act on column vectors by `Matrix.mulVec`. This covers the orthogonal and oriented orthogonal
  structure groups, which have the same Lie algebra. Dimension one gives a zero Lie algebra.
* Item 2 defines $\mathfrak g^{(1)}$ as $\ker\delta_1$. For a linear map $A:V\to\mathfrak g$,
  use $\delta_1A(u,v)=A(u)v-A(v)u$. Thus membership in the first prolongation means
  $A(u)v=A(v)u$ for all $u,v$.
* In item 3 with $(i,j)=(1,2)$, the numerator is the kernel on
  $\mathfrak g\otimes\bigwedge^2 V^*$. In finite dimension its elements are exactly the
  $\mathfrak g$-valued alternating bilinear maps $R$ for which
  $R(u,v)w+R(v,w)u+R(w,u)v=0$ for all $u,v,w$, the cyclic formula for $\delta_2 R=0$.
  Alternation is expressed by $R(u,u)=0$ for every $u$.
* The denominator is the image from $\mathfrak g^{(1)}\otimes V^*$, represented by linear
  maps $w\mapsto T(w,\cdot)$ into the first prolongation. Their Spencer differential is
  $(\delta_1 T)(u,v)=T(u,v)-T(v,u)$. The symmetry from item 2 makes the cyclic sum of this
  difference zero, so the image lies in the numerator. Changing the overall sign of either
  differential leaves the kernel or image unchanged.
* Both $R$ and $T$ are curried bilinear maps to matrices with their Lie algebra membership
  stated explicitly. The quotient is zero exactly when every $R$ in the kernel has the
  displayed form $\delta_1T$. The geometric interpretation and the other questions are
  omitted to isolate the algebraic premise that gives rise to the Riemannian contradiction.
-/

namespace OMA.S_mo_495439

open Matrix

theorem main : ∀ n : ℕ, 2 ≤ n →
    ∀ R : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ,
      (∀ u v, R u v ∈ LieAlgebra.Orthogonal.so (Fin n) ℝ) →
      (∀ u, R u u = 0) →
      (∀ u v w, (R u v) *ᵥ w + (R v w) *ᵥ u + (R w u) *ᵥ v = 0) →
      ∃ T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ,
        (∀ w u, T w u ∈ LieAlgebra.Orthogonal.so (Fin n) ℝ) ∧
        (∀ w u v, (T w u) *ᵥ v = (T w v) *ᵥ u) ∧
        ∀ u v, R u v = T u v - T v u := by
  sorry

end OMA.S_mo_495439
