import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A sharp Cohn–Elkies auxiliary function for planar sphere packing

Source: https://mathoverflow.net/questions/454107.
Formalization: accorneroluca, with Codex (gpt-6).

We take the nearest-neighbor separation to be 1. The hexagonal lattice then
has covolume √3/2, so the sharp auxiliary-function ratio f(0)/f̂(0) is
2/√3. Multiplication by the area π/4 of a radius-1/2 disk gives the optimal
packing fraction π/(2√3). Positive rescaling lets us set f̂(0) = 1.

Admissibility here uses decay of both f and f̂ as in Cohn and Elkies,
*New upper bounds on sphere packings I*, §2 and Theorem 3.1. Radialization
preserves the sign constraints and values at the origin. Mathlib uses the
Fourier kernel exp(−2πi⟪x,ξ⟫) and Lebesgue measure on the Euclidean plane.
-/

namespace OMA.S_mo_454107

open scoped FourierTransform

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def fourier (f : Plane → ℝ) : Plane → ℂ :=
  𝓕 (fun x => (f x : ℂ))

def admissible (f : Plane → ℝ) : Prop :=
  Continuous f ∧ ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ x : Plane,
    let b := C * (1 + ‖x‖) ^ (-(2 + ε))
    |f x| ≤ b ∧ ‖fourier f x‖ ≤ b

theorem main : ∃ f : Plane → ℝ, admissible f ∧
    (∀ x y : Plane, ‖x‖ = ‖y‖ → f x = f y) ∧
    (∀ x : Plane, 1 ≤ ‖x‖ → f x ≤ 0) ∧
    (∀ ξ : Plane, (fourier f ξ).im = 0 ∧ 0 ≤ (fourier f ξ).re) ∧
    fourier f 0 = 1 ∧ f 0 = 2 / Real.sqrt 3 := by
  sorry

end OMA.S_mo_454107
