import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Instances.CantorSet

/-!
# Pointwise reversibility of wild Cantor sets in spheres

Source: https://mathoverflow.net/questions/428999
Credit: @sturdy4days

The sphere is modeled as the one-point compactification of real coordinate space.
The standard Cantor set lies on the first coordinate axis. A Cantor set is wild
if no ambient homeomorphism takes it to that standard copy. For this criterion
see Georgakopoulos, *Every countable compact subset of S^n is tame*, section 3 after Theorem 3.1,
https://arxiv.org/abs/2208.11534.

The first-coordinate reflection has degree −1. By the degree classification
of self-maps of a sphere, a self-homeomorphism reverses orientation exactly
when it is homotopic to this reflection.
-/

namespace OMA.S_mo_428999

abbrev SphereModel (n : ℕ) := OnePoint (Fin n → ℝ)

def standardCantor (n : ℕ) : Set (SphereModel n) :=
  (fun t : ℝ => (↑(fun i : Fin n => if i.val = 0 then t else 0) : SphereModel n)) '' cantorSet

def IsWildCantor {n : ℕ} (Z : Set (SphereModel n)) : Prop :=
  Nonempty (Z ≃ₜ cantorSet) ∧
    ¬ ∃ h : SphereModel n ≃ₜ SphereModel n, h '' Z = standardCantor n

noncomputable def reflection (n : ℕ) : SphereModel n ≃ₜ SphereModel n :=
  (Homeomorph.piCongrRight fun i : Fin n =>
    if i.val = 0 then Homeomorph.neg ℝ else Homeomorph.refl ℝ).onePointCongr

def AmbientlyReversible {n : ℕ} (Z : Set (SphereModel n)) : Prop :=
  ∃ h : SphereModel n ≃ₜ SphereModel n,
    ContinuousMap.Homotopic (h : C(SphereModel n, SphereModel n)) (reflection n) ∧
    ∀ x ∈ Z, h x = x

/-- In each dimension at least three, do both kinds of wild Cantor set exist? -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    (∃ Z : Set (SphereModel n), IsWildCantor Z ∧ AmbientlyReversible Z) ∧
    (∃ Z : Set (SphereModel n), IsWildCantor Z ∧ ¬ AmbientlyReversible Z) := by
  sorry

end OMA.S_mo_428999
