import Mathlib

/-!
# Growth of the weighted Riesz measure of a complete conformal metric with nonnegative Ricci curvature

Source https://mathoverflow.net/questions/511764.

Setting: n ≥ 3, u a smooth positive non-radial function on ℝⁿ, and the conformal
metric g = u^(4/(n-2)) δ, assumed complete with nonnegative Ricci curvature. The
question asks whether r^(2-n) times the integral of u(-Δu) over the intrinsic
ball of radius r has finite upper limit as r tends to infinity.

Modelling choices:
* Non-radial means u is not of the form f(|x|) for any function f.
* Nonnegative Ricci curvature is the pointwise quadratic-form inequality stated
  in the post: -(n-2) u D²u + n du ⊗ du - (u Δu + |∇u|²) δ ≥ 0. The Hessian is the
  second iterated Fréchet derivative, the Laplacian is Mathlib's Laplacian, and the
  operator norm of the first derivative is the Euclidean gradient norm.
* The intrinsic distance is the infimum, over C¹ curves joining the two points
  (parametrized by [0, 1]), of the length weighted by u^(2/(n-2)), as in the post.
  Piecewise C¹ curves give the same infimum, since they can be reparametrized to
  stop at the corners.
* Completeness of g is metric completeness of this distance: every Cauchy
  sequence converges. For a Riemannian metric this is equivalent to the
  condition in the post that proper curves have infinite length.
* The trace of the curvature inequality gives Δu ≤ 0, so the integrand u(-Δu) is
  nonnegative and is integrated as a Lebesgue lintegral over the intrinsic ball.
* Finite upper limit of r^(2-n) times the integral is stated as an eventual bound
  by C r^(n-2). The base point p is arbitrary; the answer does not depend on it,
  and the statement asks for every p.
-/

open Filter MeasureTheory
open scoped ContDiff ENNReal Interval InnerProductSpace Laplacian Topology

namespace OMA.S_mo_511764

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def conformalDist {n : ℕ} (u : Space n → ℝ) (x y : Space n) : ℝ :=
  sInf {L : ℝ | ∃ γ : ℝ → Space n, ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 = y ∧
    L = ∫ t in (0 : ℝ)..1, u (γ t) ^ (2 / ((n : ℝ) - 2)) * ‖deriv γ t‖}

def IsConformallyComplete {n : ℕ} (u : Space n → ℝ) : Prop :=
  ∀ x : ℕ → Space n,
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j →
      conformalDist u (x i) (x j) < ε) →
    ∃ p : Space n, Tendsto (fun i => conformalDist u (x i) p) atTop (𝓝 0)

def NonnegativeRicci {n : ℕ} (u : Space n → ℝ) : Prop :=
  ∀ x v : Space n,
    0 ≤ -((n : ℝ) - 2) * u x * iteratedFDeriv ℝ 2 u x ![v, v] +
      (n : ℝ) * (fderiv ℝ u x v) ^ 2 -
      (u x * (Δ u) x + ‖fderiv ℝ u x‖ ^ 2) * ‖v‖ ^ 2

theorem main :
    ∀ (n : ℕ), 3 ≤ n → ∀ u : Space n → ℝ,
      ContDiff ℝ ∞ u → (∀ x, 0 < u x) →
      (¬ ∃ f : ℝ → ℝ, ∀ x, u x = f ‖x‖) →
      IsConformallyComplete u → NonnegativeRicci u →
      ∀ p : Space n, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in atTop,
        (∫⁻ x in {x | conformalDist u p x < r}, ENNReal.ofReal (u x * (-(Δ u) x))) ≤
          ENNReal.ofReal (C * r ^ (n - 2)) := by
  sorry

end OMA.S_mo_511764
