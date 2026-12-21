import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.GroupTheory.Index
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Limit set of branching random walks on hyperbolic groups

Source: https://arxiv.org/pdf/2007.13267#page=7 (Conjecture 1.4)
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

The offspring distribution is supported on the positive integers, as specified
throughout the paper. The step law need not have finite support. The visual
compactification is specified by its dense copy of the group and the estimates
of §2.1 on that copy. Completion extends the visual comparison to the boundary:
the estimates identify the Cauchy sequences and give bi-Lipschitz equivalent
metrics on the completions for each fixed visual parameter.
-/

namespace OMA.S_arxiv_2007_13267

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-- A semigroup-generating set, described by words of positive length. -/
def GeneratesSemigroup {Γ : Type*} [Group Γ] (S : Set Γ) : Prop :=
  ∀ x : Γ, ∃ w : List Γ, w ≠ [] ∧ (∀ y ∈ w, y ∈ S) ∧ w.prod = x

/-- Word length for a finite symmetric generating set. -/
noncomputable def wordLength {Γ : Type*} [Group Γ] (S : Finset Γ) (x : Γ) : ℕ :=
  sInf {n | ∃ w : List Γ, (∀ y ∈ w, y ∈ S) ∧ w.prod = x ∧ w.length = n}

/-- The Gromov product at `w` for the word metric. -/
noncomputable def gromovProduct {Γ : Type*} [Group Γ] (S : Finset Γ)
    (w x y : Γ) : ℝ :=
  ((wordLength S (w⁻¹ * x) : ℝ) + wordLength S (w⁻¹ * y) -
    wordLength S (x⁻¹ * y)) / 2

def IsWordHyperbolic {Γ : Type*} [Group Γ] (S : Finset Γ) : Prop :=
  ∃ δ : ℝ, 0 ≤ δ ∧ ∀ w x y z : Γ,
    min (gromovProduct S w x z) (gromovProduct S w y z) - δ ≤ gromovProduct S w x y

/-- Visual compactification of the group with visual parameter `a`. Its
boundary is the complement of the image of the group. -/
def IsVisualCompactification {Γ X : Type*} [Group Γ] [MetricSpace X]
    (S : Finset Γ) (a : ℝ) (ι : Γ → X) : Prop :=
  Function.Injective ι ∧ DenseRange ι ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : Γ, x ≠ y →
      a ^ (-gromovProduct S 1 x y) / C ≤ dist (ι x) (ι y) ∧
      dist (ι x) (ι y) ≤ C * a ^ (-gromovProduct S 1 x y)

/-- Law of the random walk at time `n`, starting from the identity. -/
noncomputable def walkLaw {Γ : Type*} [Group Γ] (μ : PMF Γ) : ℕ → PMF Γ
  | 0 => PMF.pure 1
  | n + 1 => (walkLaw μ n).bind (fun x => μ.map (fun y => x * y))

noncomputable def spectralRadius {Γ : Type*} [Group Γ] (μ : PMF Γ) : ℝ :=
  limsup (fun n : ℕ => ((walkLaw μ n 1).toReal) ^ (1 / (n : ℝ))) atTop

noncomputable def greenAtIdentity {Γ : Type*} [Group Γ] (μ : PMF Γ)
    (r : ℝ) (x : Γ) : ℝ :=
  ∑' n : ℕ, (walkLaw μ n x).toReal * r ^ n

/-- The deterministic growth rate `H(r)` of the Green sums on word spheres. -/
noncomputable def greenGrowth {Γ : Type*} [Group Γ] (S : Finset Γ)
    (μ : PMF Γ) (r : ℝ) : ℝ :=
  limsup (fun n : ℕ =>
    (∑' x : {x : Γ // wordLength S x = n}, greenAtIdentity μ r x) ^ (1 / (n : ℝ))) atTop

/-- Vertices of the Galton–Watson tree use reversed addresses, with child
indices beginning at zero. The first component of each mark is offspring
count and the second is the incoming edge displacement. -/
def isVertex {Γ : Type*} (mark : List ℕ → ℕ × Γ) : List ℕ → Prop
  | [] => True
  | i :: u => isVertex mark u ∧ i < (mark u).1

def position {Γ : Type*} [Group Γ] (mark : List ℕ → ℕ × Γ) : List ℕ → Γ
  | [] => 1
  | i :: u => position mark u * (mark (i :: u)).2

/-- Boundary accumulation points of all visited sites. -/
def limitSet {Γ X : Type*} [Group Γ] [MetricSpace X] (ι : Γ → X)
    (mark : List ℕ → ℕ × Γ) : Set X :=
  closure ((ι ∘ position mark) '' {u | isVertex mark u}) \ Set.range ι

theorem main :
    ∀ (Γ : Type*) [Group Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
      (S : Finset Γ),
      (∀ x ∈ S, x⁻¹ ∈ S) →
      GeneratesSemigroup (S : Set Γ) →
      IsWordHyperbolic S →
      (∀ g : Γ, ¬ (Subgroup.zpowers g).FiniteIndex) →
    ∀ (μ : PMF Γ) (ν : PMF ℕ),
      GeneratesSemigroup μ.support →
      (∀ x : Γ, μ x⁻¹ = μ x) →
      (∀ b : ℝ, 0 ≤ b →
        Summable (fun x : Γ => Real.exp (b * wordLength S x) * (μ x).toReal)) →
      ν 0 = 0 →
      HasSum (fun k : ℕ => (k : ℝ) * (ν k).toReal) (spectralRadius μ)⁻¹ →
    ∀ (X : Type*) [MetricSpace X] [CompactSpace X] (a : ℝ) (ι : Γ → X),
      1 < a → IsVisualCompactification S a ι →
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (marks : List ℕ → Ω → ℕ × Γ),
      (∀ u, Measurable (marks u)) →
      (∀ u, Measure.map (marks u) P = ν.toMeasure.prod μ.toMeasure) →
      iIndepFun marks P →
      ∀ᵐ ω ∂P,
        dimH (limitSet ι (fun u => marks u ω)) =
          ENNReal.ofReal (Real.logb a (greenGrowth S μ (spectralRadius μ)⁻¹)) := by
  sorry

end OMA.S_arxiv_2007_13267
