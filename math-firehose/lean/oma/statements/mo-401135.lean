import Mathlib

/-!
# Is Henriques' group of germs of conformal embeddings trivial?

Source: MathOverflow question 401135, https://mathoverflow.net/questions/401135
(asked by André Henriques).

Fix a small `ε > 0` and let `D_j ⊆ ℂ` be the open disc of radius `1 + jε` around `0`, for
`j ∈ {1, 2, 3}`. A group `G` is defined by generators and relations:

* Generators: the set `X` of injective holomorphic maps `f : D₂ → D₃` with `D₁ ⊆ f(D₂)`;
  the generator attached to `f` is written `[f]`.
* Relations: whenever `f, g, h ∈ X` satisfy `f|_{D₁} = (g ∘ h)|_{D₁}`, then `[f] = [g][h]`.

The question asks: "Is `G` trivial?" `main` states the affirmative answer: for every
sufficiently small `ε > 0` the group `G` is trivial.

Formalization. A map `D₂ → D₃` is represented by a function `f : ℂ → ℂ` that is holomorphic
(`DifferentiableOn ℂ`) and injective on `D₂`, maps `D₂` into `D₃`, satisfies `D₁ ⊆ f(D₂)`, and is
normalized to be `0` off `D₂`, so that generators correspond exactly to such maps. The relation
`[f] = [g][h]` is imposed whenever the composite `g ∘ h` is defined on `D₁` (that is,
`h(D₁) ⊆ D₂`) and agrees with `f` there. `G` is the corresponding presented group.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_401135

def disc (ε : ℝ) (j : ℕ) : Set ℂ :=
  Metric.ball 0 (1 + j * ε)

def IsGenerator (ε : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (disc ε 2) ∧ Set.InjOn f (disc ε 2) ∧
    Set.MapsTo f (disc ε 2) (disc ε 3) ∧ disc ε 1 ⊆ f '' disc ε 2 ∧
    Set.EqOn f 0 (disc ε 2)ᶜ

abbrev Generator (ε : ℝ) : Type :=
  {f : ℂ → ℂ // IsGenerator ε f}

def relators (ε : ℝ) : Set (FreeGroup (Generator ε)) :=
  {r | ∃ f g h : Generator ε, Set.MapsTo h.1 (disc ε 1) (disc ε 2) ∧
    Set.EqOn f.1 (g.1 ∘ h.1) (disc ε 1) ∧
    r = (FreeGroup.of f)⁻¹ * (FreeGroup.of g * FreeGroup.of h)}

abbrev HenriquesGroup (ε : ℝ) : Type :=
  PresentedGroup (relators ε)

theorem main : ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ x : HenriquesGroup ε, x = 1 := by
  sorry

end OMA.S_mo_401135
