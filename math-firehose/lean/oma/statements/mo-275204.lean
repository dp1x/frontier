import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Data.Set.Card
import Mathlib.Topology.UnitInterval

/-!
# The critical-point bound for a null-homotopy of sphere height functions

John Pardon, MathOverflow 275204
https://mathoverflow.net/questions/275204

The sharpness conjecture says that the family of height functions on Sⁿ cannot be contracted
to a single function while each function in the homotopy has at most 2n + 1 critical points.

Smoothness is expressed using the radial extension off the sphere. Its differential vanishes
on the radial direction, so its full differential at a sphere point is zero exactly when that
point is critical for the original function. The function space carries the C∞ topology.
Compactness of the sphere lets us express continuity into this topology by joint continuity
of every derivative of the radial extension evaluated on the sphere.

Formalized by Codex for Alienchisel.
-/

open scoped ContDiff

namespace OMA.S_mo_275204

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

abbrev Sphere (n : ℕ) := Metric.sphere (0 : Ambient n) 1

/-- Extend a sphere function along rays. Its value at the origin is immaterial. -/
noncomputable def radialExtension {n : ℕ} (f : Sphere n → ℝ) (x : Ambient n) : ℝ :=
  if hx : x = 0 then 0
  else f ⟨NormedSpace.normalize x, mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hx)⟩

/-- The function is smooth and has at most `k` critical points on the sphere. -/
def SmoothWithFewCriticalPoints {n : ℕ} (k : ℕ) (f : Sphere n → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (radialExtension f) ({0}ᶜ : Set (Ambient n)) ∧
    {x : Sphere n | fderiv ℝ (radialExtension f) x.1 = 0}.encard ≤ k

/-- A contraction of the height-function family within the smooth functions with the given bound. -/
def HeightFamilyNullHomotopic (n k : ℕ) : Prop :=
  ∃ F : unitInterval → Sphere n → Sphere n → ℝ,
    (∀ t v, SmoothWithFewCriticalPoints k (F t v)) ∧
    (∀ m : ℕ, Continuous fun p : unitInterval × Sphere n × Sphere n ↦
      iteratedFDeriv ℝ m (radialExtension (F p.1 p.2.1)) p.2.2.1) ∧
    (∀ v w : Sphere n, F 0 v w = inner ℝ v.1 w.1) ∧
    ∃ g : Sphere n → ℝ, ∀ v, F 1 v = g

theorem main : ∀ n : ℕ, 0 < n → ¬ HeightFamilyNullHomotopic n (2 * n + 1) := by
  sorry

end OMA.S_mo_275204
