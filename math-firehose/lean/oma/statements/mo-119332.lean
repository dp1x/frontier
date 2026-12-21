import Mathlib

/-!
# Isometric extension of a simple disk to a Zoll sphere

Source: https://mathoverflow.net/questions/119332 (alvarezpaiva)
Credit: @destroy314

The main question is about the two-disk. The definitions also make sense for
the n-disk mentioned in the post. Smooth data on the closed disk are given
by extensions to a neighborhood. On the sphere only the tangential part of
the metric is used. Any smooth sphere metric admits such an ambient extension
using radial projection and a positive metric in the normal direction.
-/

open scoped ContDiff

namespace OMA.S_mo_119332

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev MetricField (n : ℕ) := E n → E n →L[ℝ] E n →L[ℝ] ℝ

def disk (n : ℕ) := Metric.closedBall (0 : E n) 1
def sphere (n : ℕ) := Metric.sphere (0 : E (n + 1)) 1

variable {n : ℕ}

def MetricNear (g : MetricField n) (S : Set (E n)) : Prop :=
  ∃ U : Set (E n), IsOpen U ∧ S ⊆ U ∧ ContDiffOn ℝ ∞ g U ∧
    ∀ x ∈ U, (∀ v w, g x v w = g x w v) ∧ (∀ v, v ≠ 0 → 0 < g x v v)

/-- The Euler–Lagrange expression for kinetic energy, evaluated against
a fixed ambient vector w. For a constrained geodesic it vanishes on tangent vectors. -/
def EL (g : MetricField n) (c : ℝ → E n) (t : ℝ) (w : E n) : ℝ :=
  deriv (fun r => g (c r) (deriv c r) w) t -
    (fderiv ℝ g (c t) w) (deriv c t) (deriv c t) / 2

/-- The linearization of the geodesic equation is the Jacobi equation.
A Jacobi field vanishing at both ends of any segment in the disk must vanish
throughout that segment. The extensions of c and J outside the segment are free. -/
def NoConjugatePoints (g : MetricField n) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ c J : ℝ → E n,
    ContDiff ℝ ∞ c → ContDiff ℝ ∞ J →
    (∀ t ∈ Set.Icc 0 T, c t ∈ disk n ∧ ∀ w, EL g c t w = 0) →
    (∀ t ∈ Set.Icc 0 T, ∀ w,
      deriv (fun s : ℝ => EL g (fun r => c r + s • J r) t w) 0 = 0) →
    J 0 = 0 → J T = 0 → ∀ t ∈ Set.Icc 0 T, J t = 0

/-- The defining function (‖x‖² - 1)/2 has positive second derivative
along each nonzero tangent geodesic jet at the boundary. -/
def StrictlyConvexBoundary (g : MetricField n) : Prop :=
  ∀ c : ℝ → E n, ContDiff ℝ ∞ c → ‖c 0‖ = 1 →
    deriv c 0 ≠ 0 → inner ℝ (c 0) (deriv c 0) = 0 →
    (∀ w, EL g c 0 w = 0) →
    0 < ‖deriv c 0‖ ^ 2 + inner ℝ (c 0) (deriv (deriv c) 0)

/-- Every unit tangent initial condition gives a simple closed geodesic
of the same length L. The sphere is the unit sphere as a smooth manifold. -/
def Zoll (h : MetricField (n + 1)) : Prop :=
  MetricNear h (sphere n) ∧
  ∃ L : ℝ, 0 < L ∧ ∀ x ∈ sphere n, ∀ v : E (n + 1),
    inner ℝ x v = 0 → h x v v = 1 →
    ∃ c : ℝ → E (n + 1), ContDiff ℝ ∞ c ∧ c 0 = x ∧ deriv c 0 = v ∧
      (∀ t : ℝ, c t ∈ sphere n ∧ h (c t) (deriv c t) (deriv c t) = 1 ∧
        ∀ w, inner ℝ (c t) w = 0 → EL h c t w = 0) ∧
      Function.Periodic c L ∧ Set.InjOn c (Set.Ico 0 L)

/-- A smooth injective immersion of the compact disk is an embedding.
The metric identity enforces injectivity of its differential up to the boundary. -/
def EmbedsIsometrically (g : MetricField n) (h : MetricField (n + 1)) : Prop :=
  ∃ f : E n → E (n + 1), (∃ U, IsOpen U ∧ disk n ⊆ U ∧ ContDiffOn ℝ ∞ f U) ∧
    Set.InjOn f (disk n) ∧ Set.MapsTo f (disk n) (sphere n) ∧
    ∀ x ∈ disk n, ∀ v w, h (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) = g x v w

def ExtensionQuestion (d : ℕ) : Prop :=
  ∀ g : MetricField d, MetricNear g (disk d) → NoConjugatePoints g →
    StrictlyConvexBoundary g →
    ∃ h : MetricField (d + 1), Zoll h ∧ EmbedsIsometrically g h

theorem main : ExtensionQuestion 2 := by
  sorry

end

end OMA.S_mo_119332
