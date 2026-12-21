import Mathlib

/-!
# Closed manifolds without smooth finite group actions

Source https://mathoverflow.net/questions/253815.

The question: if a smooth manifold admits no effective smooth action of a
nontrivial finite group, does it also admit no effective continuous action of a
nontrivial finite group? Equivalently (a comment by YCor), if the diffeomorphism
group is torsion free, is the homeomorphism group torsion free?

Modelling choices:
* Manifold means closed connected smooth manifold: a compact, connected,
  Hausdorff, second countable smooth manifold without boundary, modelled on real
  Euclidean space of some dimension n. The motivation in the post (isometry
  groups of compact Riemannian manifolds are compact Lie groups) and the cited
  literature concern closed manifolds, and a comment asks whether closed and
  connected is implicit. The noncompact case is not stated here.
* A nontrivial finite group is given by a group law on `Fin k` with `1 < k`; every
  finite group is isomorphic to one of these.
* An effective action is an injective group homomorphism into the homeomorphism
  group. The group carries the discrete topology, so continuity of the action is
  continuity of each element, which holds for homeomorphisms.
* An action is smooth when every element acts by a smooth map. The inverse of
  each element then also acts smoothly, so every element acts by a
  diffeomorphism.
-/

namespace OMA.S_mo_253815

open scoped Manifold ContDiff

def HasFiniteAction (M : Type*) [TopologicalSpace M] (admissible : (M ≃ₜ M) → Prop) : Prop :=
  ∃ (k : ℕ) (groupLaw : Group (Fin k)),
    1 < k ∧
      letI := groupLaw
      ∃ ρ : Fin k →* (M ≃ₜ M), Function.Injective ρ ∧ ∀ g, admissible (ρ g)

theorem main :
    ∀ (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M],
      (¬ HasFiniteAction M (fun h => ContMDiff (𝓡 n) (𝓡 n) ∞ (h : M → M))) →
        ¬ HasFiniteAction M (fun _ => True) := by
  sorry

end OMA.S_mo_253815
