import Mathlib

/-!
# Diophantine approximation by periodic points in the Julia set

Source: MathOverflow question 233020, https://mathoverflow.net/questions/233020

Let `f` be a rational map of degree `q > 1`, or just a quadratic binomial `z ^ 2 + c` (the question
explicitly allows restricting to this family). Let `F` be the field generated over `ℚ` by the
coefficients of `f`, and for an algebraic point `y` let `d(y) = [F(y) : F]`. A point `x` of the Julia
set `J_f` is called Diophantine if there is `K < ∞` such that `|x - y| ≫_x d(y) ^ (-K)` for all
periodic points `y`, and approachable if there is `k > 0` such that `|x - y| < d(y) ^ (-k)` has
infinitely many solutions in periodic points `y`. For `f = z ^ 2` these are the theorems of Khinchin
(almost every point is Diophantine) and Dirichlet (every point is approachable). The question asks:
(i) are `μ_f`-almost all points Diophantine, where `μ_f` is the measure of maximal entropy of
Brolin and Lyubich, and (ii) is every point of `J_f` approachable? `main` states that both answers
are yes, for every map `z ^ 2 + c` with `c ∈ ℂ`.

Formalization. `quad c` is the map `z ↦ z ^ 2 + c` and its periodic points are
`Function.periodicPts (quad c)`, the points `y` with `(quad c)^[n] y = y` for some `n > 0`. The field
`F` is `ℚ(c)`, so `degOver c y` is the degree of the minimal polynomial of `y` over
`IntermediateField.adjoin ℚ {c}` (periodic points are roots of the monic polynomials
`(quad c)^[n] z - z` with coefficients in `ℤ[c]`, hence have positive degree). The Julia set of a
polynomial is the boundary of its filled Julia set, the set of points with bounded forward orbit.
By the theorem of Lyubich the measure of maximal entropy is the weak limit of the averages of the
point masses at the `2 ^ n` fixed points of `(quad c)^[n]`, counted with multiplicity; all of these
points lie in the compact filled Julia set, so the limit can be tested against bounded continuous
functions on `ℂ`. `IsMaxEntropyMeasure c μ` records exactly this property; the probability measure
it describes exists and is unique, and part (i) is stated for every such `μ`. The fixed points of
`(quad c)^[n]` with multiplicity are the roots of `iterPoly c n - X`, where `iterPoly c n` is the
`n`-fold composition of `X ^ 2 + c`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_233020

open Polynomial MeasureTheory Filter Topology

def quad (c : ℂ) (z : ℂ) : ℂ := z ^ 2 + c

noncomputable def degOver (c y : ℂ) : ℕ :=
  (minpoly (IntermediateField.adjoin ℚ ({c} : Set ℂ)) y).natDegree

def filledJulia (c : ℂ) : Set ℂ :=
  {z | Bornology.IsBounded (Set.range fun n : ℕ => (quad c)^[n] z)}

def julia (c : ℂ) : Set ℂ := frontier (filledJulia c)

noncomputable def iterPoly (c : ℂ) (n : ℕ) : ℂ[X] :=
  (fun p : ℂ[X] => (X ^ 2 + C c).comp p)^[n] X

def IsMaxEntropyMeasure (c : ℂ) (μ : Measure ℂ) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ g : BoundedContinuousFunction ℂ ℝ,
    Tendsto (fun n : ℕ => (((iterPoly c n - X).roots.map g).sum / 2 ^ n : ℝ)) atTop
      (𝓝 (∫ z, g z ∂μ))

def IsDiophantine (c x : ℂ) : Prop :=
  ∃ K : ℝ, ∃ A : ℝ, 0 < A ∧ ∀ y ∈ Function.periodicPts (quad c),
    A * (degOver c y : ℝ) ^ (-K) ≤ ‖x - y‖

def IsApproachable (c x : ℂ) : Prop :=
  ∃ k : ℝ, 0 < k ∧
    {y | y ∈ Function.periodicPts (quad c) ∧ ‖x - y‖ < (degOver c y : ℝ) ^ (-k)}.Infinite

theorem main :
    ∀ c : ℂ, (∀ μ : Measure ℂ, IsMaxEntropyMeasure c μ → ∀ᵐ x ∂μ, IsDiophantine c x) ∧
      ∀ x ∈ julia c, IsApproachable c x := by
  sorry

end OMA.S_mo_233020
