import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# The homotopy type of TOP(4)/PL(4)

Ricardo Andrade, MathOverflow 106971 (2012, CC BY-SA 3.0).
Source: https://mathoverflow.net/questions/106971

We use the last model in the author's edit. In each simplicial degree take
cosets of the fibre-preserving PL families in the continuous families of
homeomorphisms of real four-space, then take geometric realization. The
construction below presents both quotients at once. The copies of each
standard simplex in the realization are indexed by a set, with the disjoint
union topology. A PL map on the noncompact polyhedron is locally piecewise
affine on finite polyhedral covers. Both directions of a PL change of
coordinates are included.

The realization of a simplicial set is a CW complex, so its path components
and homotopy groups characterize whether it has type K(Z/2,3). The main
statement asks for the negative answer to equivalence in the source.
An earlier formulation by @itsreiji in upstream PR 241085 used the homotopy
fibre of the map of groups. That fibre models the loop space of the desired
fibre of classifying spaces. Here the realization is taken before computing
the homotopy groups of the desired space itself.
-/

namespace OMA.S_mo_106971

abbrev E := Fin 4 → ℝ
abbrev TOP := E ≃ₜ E

noncomputable local instance : TopologicalSpace TOP :=
  TopologicalSpace.induced (fun h : TOP => (⟨h, h.continuous⟩ : C(E, E)))
    ContinuousMap.compactOpen

abbrev Delta (k : ℕ) := stdSimplex ℝ (Fin (k + 1))
abbrev Family (k : ℕ) := C(Delta k, TOP)
abbrev Ambient (k : ℕ) := (Fin (k + 1) → ℝ) × E
abbrev Domain (k : ℕ) : Set (Ambient k) := {z | z.1 ∈ stdSimplex ℝ (Fin (k + 1))}

/-- A finite intersection of closed affine half-spaces. -/
def Polyhedron {k : ℕ} (P : Set (Ambient k)) : Prop :=
  ∃ (m : ℕ) (f : Fin m → Ambient k →ᵃ[ℝ] ℝ), P = {z | ∀ i, f i z ≤ 0}

/-- Local polyhedral pieces for the second coordinate of a map over Δᵏ.
The first coordinate is the identity and hence affine. -/
def LocallyPL {k : ℕ} (f : Delta k → E → E) : Prop :=
  ∀ z ∈ Domain k, ∃ U : Set (Ambient k), IsOpen U ∧ z ∈ U ∧
    ∃ (m : ℕ) (P : Fin m → Set (Ambient k)) (A : Fin m → Ambient k →ᵃ[ℝ] E),
      (∀ i, Polyhedron (P i)) ∧
      (∀ w ∈ U ∩ Domain k, ∃ i, w ∈ P i) ∧
      ∀ (i : Fin m) (t : Delta k) (v : E), (t.val, v) ∈ U ∩ P i →
        f t v = A i (t.val, v)

/-- Geometric realization begins with one topological simplex per singular simplex. -/
abbrev Cells := Σ k : ℕ, Σ _ : Family k, Delta k

/-- Generate the identifications for levelwise left cosets and for the
simplex operators in the geometric realization. -/
inductive Gluing : Cells → Cells → Prop where
  | coset {k : ℕ} (σ τ : Family k) (t : Delta k)
      (forward : LocallyPL (fun s v => (σ s).symm (τ s v)))
      (backward : LocallyPL (fun s v => (τ s).symm (σ s v))) :
      Gluing ⟨k, σ, t⟩ ⟨k, τ, t⟩
  | simplex {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1)) (σ : Family k) (t : Delta m) :
      Gluing ⟨m, ⟨fun s => σ (stdSimplex.map φ s),
        σ.continuous.comp (stdSimplex.continuous_map φ)⟩, t⟩
        ⟨k, σ, stdSimplex.map φ t⟩

abbrev Realization := Quot Gluing

/-- The Eilenberg–Mac Lane homotopy groups on a connected CW complex. -/
def HasTypeK23 (X : Type) [TopologicalSpace X] : Prop :=
  PathConnectedSpace X ∧
  (∀ x : X, Nonempty (HomotopyGroup.Pi 3 X x ≃* Multiplicative (ZMod 2))) ∧
  ∀ (k : ℕ) (x : X), 0 < k → k ≠ 3 → Subsingleton (HomotopyGroup.Pi k X x)

theorem main : ¬ HasTypeK23 Realization := by
  sorry

end OMA.S_mo_106971
