import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# A compact reduced irreducible complex space with no manifold embedding

Source: https://mathoverflow.net/questions/293472 (YangMills)
Credit: @destroy314

Use the local analytic-set model of reduced complex spaces. Holomorphic
functions are locally restrictions of ambient holomorphic functions, so
only the reduced structure is carried. The target may be noncompact.
-/

open scoped Manifold ContDiff Topology
open Filter

namespace OMA.S_mo_293472

abbrev Cn (n : ℕ) := Fin n → ℂ

/-- A is locally a common zero set on S. The defining functions extend
holomorphically to an ambient neighborhood at each point of S. -/
def AnalyticIn {n : ℕ} (S A : Set (Cn n)) : Prop :=
  A ⊆ S ∧ ∀ z ∈ S, ∃ (m : ℕ) (F : Cn n → Cn m),
    AnalyticAt ℂ F z ∧ ∀ᶠ w in 𝓝[S] z, w ∈ A ↔ F w = 0

/-- The ambient dimension can vary from chart to chart, even at singularities.
Only the restriction of coord to dom is used. -/
structure Patch (X : Type*) where
  dim : ℕ
  dom : Set X
  coord : X → Cn dim

variable {X : Type*} [TopologicalSpace X]

/-- A local holomorphic extension of the change from u-coordinates to
v-coordinates. Both coordinate functions are used only near x. -/
def ExtendsAt {n m : ℕ} (u : X → Cn n) (v : X → Cn m) (x : X) : Prop :=
  ∃ F : Cn n → Cn m, AnalyticAt ℂ F (u x) ∧ ∀ᶠ y in 𝓝 x, F (u y) = v y

def ReducedAtlas (a : X → Patch X) : Prop :=
  (∀ p : X, p ∈ (a p).dom ∧ IsOpen (a p).dom ∧
    Topology.IsEmbedding (fun x : ↥(a p).dom => (a p).coord x) ∧
    ∃ U : Set (Cn (a p).dim), IsOpen U ∧ AnalyticIn U ((a p).coord '' (a p).dom)) ∧
  ∀ p q : X, ∀ x ∈ (a p).dom ∩ (a q).dom,
    ExtendsAt (a p).coord (a q).coord x

def ClosedAnalytic (a : X → Patch X) (Z : Set X) : Prop :=
  IsClosed Z ∧ ∀ p : X, AnalyticIn ((a p).coord '' (a p).dom)
    ((a p).coord '' ((a p).dom ∩ Z))

def AnalyticallyIrreducible (a : X → Patch X) : Prop :=
  Nonempty X ∧ ∀ Z W : Set X, ClosedAnalytic a Z → ClosedAnalytic a W →
    Z ∪ W = Set.univ → Z = Set.univ ∨ W = Set.univ

/-- The image must be analytic. In local coordinates both the embedding
and its inverse on that image must have holomorphic extensions. -/
def EmbedsInManifold (a : X → Patch X) : Prop :=
  ∃ (n : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
    (_ : SecondCountableTopology M) (_ : ChartedSpace (Cn n) M)
    (_ : IsManifold 𝓘(ℂ, Cn n) ω M) (f : X → M),
    Topology.IsEmbedding f ∧
    (∀ q : M, let c := chartAt (Cn n) q
              AnalyticIn c.target (c '' (c.source ∩ Set.range f))) ∧
    ∀ x : X, let v := fun y => chartAt (Cn n) (f x) (f y)
             ExtendsAt (a x).coord v x ∧ ExtendsAt v (a x).coord x

theorem main :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : SecondCountableTopology Y)
      (_ : CompactSpace Y) (a : Y → Patch Y),
      ReducedAtlas a ∧ AnalyticallyIrreducible a ∧ ¬ EmbedsInManifold a := by
  sorry

end OMA.S_mo_293472
