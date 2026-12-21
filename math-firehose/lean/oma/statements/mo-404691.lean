import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Prime factors after Dehn surgery on a link in the 3-sphere

Arshak Aivazian, MathOverflow 404691
https://mathoverflow.net/questions/404691

Use the topological description of surgery. The link components are the
cores of disjoint solid tori. Removing their interiors and filling the
boundary tori by arbitrary homeomorphisms gives precisely the manifolds
with a homeomorphic exterior of the filling cores. Using open charts
extending past the unit disks supplies collars on both sides.

Count nontrivial prime summands with multiplicity, so the 3-sphere
contributes zero. The bound may depend only on the number of components.

Formalized by Codex for Alienchisel.
-/

namespace OMA.S_mo_404691

abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Sphere3 := ↥(Metric.sphere (0 : Eucl 4) 1)
abbrev Tube := ↥(Metric.sphere (0 : Eucl 2) 1) × Eucl 2

/-- A closed connected topological 3-manifold. -/
structure ThreeManifold where
  space : Type
  topology : TopologicalSpace space
  hausdorff : @T2Space space topology
  compact : @CompactSpace space topology
  connected : @ConnectedSpace space topology
  charts : @ChartedSpace (Eucl 3) _ space topology

instance (M : ThreeManifold) : TopologicalSpace M.space := M.topology

/-- Disjoint tubular neighborhoods, indexed by the components of the link. -/
structure Tubes (N : ℕ) (X : Type) [TopologicalSpace X] where
  chart : Fin N → Tube → X
  embedding : ∀ i, Topology.IsOpenEmbedding (chart i)
  disjoint : ∀ i j, i ≠ j → Disjoint (Set.range (chart i)) (Set.range (chart j))

def exterior {N : ℕ} {X : Type} [TopologicalSpace X] (t : Tubes N X) : Set X :=
  {x | ¬ ∃ (i : Fin N) (u : Tube), ‖u.2‖ < 1 ∧ t.chart i u = x}

/-- A homeomorphism of the exteriors identifies their boundary components
and imposes no restriction on the slopes of the filling meridians. -/
def Surgery (N : ℕ) (M : ThreeManifold) : Prop :=
  ∃ (t : Tubes N Sphere3) (s : Tubes N M.space),
    Nonempty (↥(exterior t) ≃ₜ ↥(exterior s))

def punctured {X : Type} (c : Eucl 3 → X) : Set X :=
  (c '' Metric.ball 0 1)ᶜ

def rim {X : Type} (c : Eucl 3 → X) : Set ↥(punctured c) :=
  Subtype.val ⁻¹' (c '' Metric.sphere 0 1)

/-- Delete an open ball from each summand. The two remaining pieces
embed in M, cover M, and meet exactly along both boundary spheres. -/
def ConnectedSum (M A B : ThreeManifold) : Prop :=
  ∃ (a : Eucl 3 → A.space) (b : Eucl 3 → B.space),
    Topology.IsOpenEmbedding a ∧ Topology.IsOpenEmbedding b ∧
    ∃ (f : ↥(punctured a) → M.space) (g : ↥(punctured b) → M.space),
      Topology.IsEmbedding f ∧ Topology.IsEmbedding g ∧
      Set.range f ∪ Set.range g = Set.univ ∧
      Set.range f ∩ Set.range g = f '' rim a ∧
      Set.range f ∩ Set.range g = g '' rim b

def IsSphere (M : ThreeManifold) : Prop :=
  Nonempty (M.space ≃ₜ Sphere3)

def NontrivialPrime (M : ThreeManifold) : Prop :=
  ¬ IsSphere M ∧ ∀ A B, ConnectedSum M A B → IsSphere A ∨ IsSphere B

/-- A finite prime decomposition, recording the number of factors. -/
inductive PrimeCount : ThreeManifold → ℕ → Prop where
  | sphere {M} : IsSphere M → PrimeCount M 0
  | prime {M} : NontrivialPrime M → PrimeCount M 1
  | sum {M A B i j} : ConnectedSum M A B → PrimeCount A i → PrimeCount B j →
      PrimeCount M (i + j)

theorem main : ∀ N : ℕ, ∃ bound : ℕ, ∀ M : ThreeManifold, Surgery N M →
    ∀ k : ℕ, PrimeCount M k → k ≤ bound := by
  sorry

end OMA.S_mo_404691
