import Mathlib

/-!
# Polytopality of order complexes of open Bruhat intervals

Source: https://mathoverflow.net/questions/353195

Let `W` be a Coxeter group with its Bruhat order, and let `u < v` in `W`. The order complex
`Δ(u, v)` of the open interval `(u, v)` is the simplicial complex whose faces are the chains of
`(u, v)`. By Björner and Wachs, its geometric realization is homeomorphic to a sphere (of dimension
`ℓ(v) - ℓ(u) - 2`). The post asks what is known about when `Δ(u, v)` is polytopal, that is,
isomorphic to the boundary complex of a simplicial convex polytope.

`main` states the natural conjecture behind the question: for every Coxeter system and every
`u ≤ v` with `ℓ(v) ≥ ℓ(u) + 2`, the order complex `Δ(u, v)` is polytopal. (When
`ℓ(v) = ℓ(u) + 1` the open interval is empty and `Δ(u, v)` is the empty sphere, which is excluded.)
A disproof is a Bruhat interval whose order complex is not the boundary complex of any simplicial
polytope. Intervals of length at most `4` give spheres of dimension at most `2`, which are polytopal
by Steinitz's theorem; the question concerns longer intervals.

Formalization. `cs : CoxeterSystem M W` is a Coxeter system for an arbitrary Coxeter matrix `M`.
The Bruhat order is the reflexive transitive closure of the relation `x → x t` for reflections `t`
with `ℓ(x) < ℓ(x t)` (Björner–Brenti, *Combinatorics of Coxeter Groups*, Definition 2.1.1), where
`ℓ` is Mathlib's `cs.length` and reflections are the conjugates of the simple reflections
(`cs.IsReflection`). A chain is a finite set of pairwise comparable elements. The order complex of
the finite set `(u, v)` is polytopal when the elements of `(u, v)` can be placed at points `p x` of
some `ℝ^d` so that the vertex sets of the proper faces of the polytope `conv {p x}` are exactly the
chains: a finite set `S ⊆ (u, v)` is a chain iff `S ≠ (u, v)` and some linear functional `a` with a
constant `c` satisfies `a(p x) ≤ c` for all `x ∈ (u, v)`, with equality exactly for `x ∈ S`. Every
face of a polytope is exposed, so these sets `S` are the vertex sets of the faces of the polytope
other than the polytope itself (the empty face included); the condition on singletons makes the
points `p x` distinct vertices, and since every subset of a chain is a chain, every proper face is a
simplex, so the polytope is simplicial with boundary complex `Δ(u, v)`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_353195

def BruhatLE {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    W → W → Prop :=
  Relation.ReflTransGen fun x y => ∃ t : W, cs.IsReflection t ∧ y = x * t ∧ cs.length x < cs.length y

def openInterval {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (u v : W) :
    Set W :=
  {z | BruhatLE cs u z ∧ z ≠ u ∧ BruhatLE cs z v ∧ z ≠ v}

def IsChain {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (S : Finset W) :
    Prop :=
  ∀ x ∈ S, ∀ y ∈ S, BruhatLE cs x y ∨ BruhatLE cs y x

def OrderComplexIsPolytopal {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (u v : W) : Prop :=
  (openInterval cs u v).Finite ∧
    ∃ (d : ℕ) (p : W → Fin d → ℝ), ∀ S : Finset W, (S : Set W) ⊆ openInterval cs u v →
      (IsChain cs S ↔ ((S : Set W) ≠ openInterval cs u v ∧
        ∃ (a : Fin d → ℝ) (c : ℝ), ∀ x ∈ openInterval cs u v,
          ∑ i, a i * p x i ≤ c ∧ (∑ i, a i * p x i = c ↔ x ∈ S)))

theorem main : ∀ (B : Type) (M : CoxeterMatrix B) (W : Type) [Group W] (cs : CoxeterSystem M W)
    (u v : W), BruhatLE cs u v → cs.length u + 2 ≤ cs.length v → OrderComplexIsPolytopal cs u v := by
  sorry

end OMA.S_mo_353195
