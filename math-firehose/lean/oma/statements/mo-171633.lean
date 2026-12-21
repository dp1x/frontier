import Mathlib

/-!
# Parametrized smooth approximation of homeomorphisms of the 2-disk

Source https://mathoverflow.net/questions/171633.

The question: can every continuous map from the n-disk to the group of
homeomorphisms of a compact surface S relative to its boundary be approximated
by a continuous map into the diffeomorphisms of S relative to the boundary, the
diffeomorphism group carrying the C⁰ topology? The post says it is mainly about
S equal to the 2-disk, and this file states that case for every n.

Modelling choices:
* The parameter space is the closed Euclidean unit n-disk and the surface is the
  closed Euclidean unit 2-disk; n = 0 is the unparametrized case.
* Relative to the boundary means that every map fixes each boundary point.
* A family of homeomorphisms is continuous into the homeomorphism group with the
  compact-open (C⁰) topology exactly when the evaluation map on the product of
  the parameter disk and the surface is jointly continuous, since both disks are
  compact Hausdorff.
* A diffeomorphism of the closed disk is smooth up to the boundary in both
  directions: the map and its inverse agree on the disk with ambient maps that
  are `ContDiffOn` the closed disk.
* Approximation is uniform closeness over all parameters and points of the
  disk. Since the parameter disk is compact and the sup metric induces the C⁰
  topology on the homeomorphism group, this is approximation in the topology of
  continuous maps from the parameter disk into that group.
-/

open scoped ContDiff

namespace OMA.S_mo_171633

abbrev Disk (n : ℕ) := ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)

def FixesBoundary (f : Disk 2 → Disk 2) : Prop :=
  ∀ x : Disk 2, ‖(x : EuclideanSpace ℝ (Fin 2))‖ = 1 → f x = x

def SmoothOnDisk (f : Disk 2 → Disk 2) : Prop :=
  ∃ g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
    ContDiffOn ℝ ∞ g (Metric.closedBall 0 1) ∧
    ∀ x : Disk 2, g x = (f x : EuclideanSpace ℝ (Fin 2))

theorem main :
    ∀ (n : ℕ) (f : Disk n → (Disk 2 ≃ₜ Disk 2)),
      Continuous (fun z : Disk n × Disk 2 => f z.1 z.2) →
      (∀ p, FixesBoundary (f p)) →
      ∀ ε : ℝ, 0 < ε →
        ∃ g : Disk n → (Disk 2 ≃ₜ Disk 2),
          Continuous (fun z : Disk n × Disk 2 => g z.1 z.2) ∧
          (∀ p, FixesBoundary (g p) ∧ SmoothOnDisk (g p) ∧ SmoothOnDisk (g p).symm) ∧
          ∀ p x, dist (g p x : EuclideanSpace ℝ (Fin 2)) (f p x) < ε := by
  sorry

end OMA.S_mo_171633
