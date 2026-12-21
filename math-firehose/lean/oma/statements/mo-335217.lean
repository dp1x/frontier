import Mathlib

/-!
# Cylindrical coordinates in a quotient of a symmetric space

Source: https://mathoverflow.net/questions/335217
Credit: @Cameron-Lyons

Use global normal coordinates (axis arclength, parallel normal vector),
with the two ends identified by the normal holonomy. An orthonormal
coframe need not be a coordinate coframe. Here are the coframe and
the Hessian in the parallel spectral model of the second variation.

Along the unit-time perpendicular from the foot to z, diagonalize
-R(·,v)v with eigenvalues kᵢ² and parallel translate the basis. This
operator is constant because the space is symmetric. The unit axis
tangent e need not be an eigenvector. The exact Jacobi equation is
Jᵢ'' = kᵢ² Jᵢ. Moving the foot with speed s and the parallel normal
coordinate with derivative b gives initial data (s e, b), with b ⟂ e.
Thus coframe is the differential in the orthonormal endpoint basis.
The gradient of half the squared distance is the terminal velocity,
so its derivative is J'(1). Equivalently its quadratic form is the
minimum of the index integral over fields with the endpoint prescribed
and the initial value tangent to the axis. There is no second fundamental
form term because the axis is a geodesic.

We verify both formulas, the exact correction and kernel, and equivariance
under every orthogonal change between spectral frames, including the
twist of the cyclic quotient. The formulas include the zero frequencies
and the axis itself. The Hessian of d² is twice H.
-/

namespace OMA.S_mo_335217

open Filter Set Function Real MeasureTheory
open scoped Topology Real ContDiff

noncomputable section

abbrev V (n : ℕ) := Fin n → ℝ

def sn (k t : ℝ) := if k = 0 then t else sinh (t*k) / k
def A (k : ℝ) := cosh k / sn k 1
def B (k : ℝ) := 1 / sn k 1

variable {n : ℕ}

def pair (x y : V n) := ∑ i, x i * y i

def field (k e : V n) (s : ℝ) (b : V n) (i : Fin n) (t : ℝ) :=
  cosh (t*k i) * (s*e i) + sn (k i) t * b i

def coframe (k e : V n) (s : ℝ) (b : V n) : V n := fun i => field k e s b i 1

def den (k e : V n) := ∑ i, A (k i) * e i ^ 2

def speed (k e z : V n) := (∑ i, B (k i) * e i * z i) / den k e

def H (k e z : V n) : V n := fun i => A (k i) * z i - B (k i) * e i * speed k e z

def indexForm (k : V n) (W : Fin n → ℝ → ℝ) :=
  ∑ i, ∫ t in (0 : ℝ)..1, (deriv (W i) t)^2 + (k i * W i t)^2

def admitted (e z : V n) (W : Fin n → ℝ → ℝ) : Prop :=
  (∀ i, ContDiff ℝ 1 (W i)) ∧ (∃ s : ℝ, ∀ i, W i 0 = s * e i) ∧ ∀ i, W i 1 = z i

def rotate (T : Fin n → V n) (z : V n) : V n := fun i => ∑ j, T i j * z j

def compatible (k l : V n) (T : Fin n → V n) : Prop :=
  (∀ x y, pair (rotate T x) (rotate T y) = pair x y) ∧
  ∀ i j, T i j ≠ 0 → l i = k j

theorem main :
    ∀ n : ℕ, ∀ k e : V n, (∀ i, 0 ≤ k i) → pair e e = 1 →
      0 < den k e ∧
      (∀ s b i, field k e s b i 0 = s * e i ∧ deriv (field k e s b i) 0 = b i ∧
        ∀ t, deriv (deriv (field k e s b i)) t = k i ^ 2 * field k e s b i t) ∧
      (∀ z, ∃! p : ℝ × V n, pair e p.2 = 0 ∧ coframe k e p.1 p.2 = z) ∧
      (∀ s b, pair e b = 0 → speed k e (coframe k e s b) = s ∧
        ∀ i, deriv (field k e s b i) 1 = H k e (coframe k e s b) i) ∧
      (∀ z, IsLeast (indexForm k '' {W | admitted e z W}) (pair z (H k e z)) ∧
        0 ≤ pair z (H k e z) ∧
        (pair z (H k e z) = 0 ↔ (∃ s, ∀ i, z i = s * e i) ∧ ∀ i, k i * z i = 0)) ∧
      (∀ z w, pair w (H k e z) = pair z (H k e w)) ∧
      ∀ l T, compatible k l T →
        (∀ s b, coframe l (rotate T e) s (rotate T b) = rotate T (coframe k e s b)) ∧
        ∀ z, H l (rotate T e) (rotate T z) = rotate T (H k e z) := by
  sorry

end

end OMA.S_mo_335217
