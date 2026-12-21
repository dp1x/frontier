import Mathlib

/-!
# Homomorphisms between diffeomorphism groups of spheres of different dimensions

Source: MathOverflow question 497847, https://mathoverflow.net/questions/497847

The question asks: "Are there non-trivial homomorphisms between any `Diff Sⁿ` and `Diff Sᵐ`,
`n, m > 0`?", where `Diff Sⁿ` is the group of orientation preserving diffeomorphisms of `Sⁿ`; the
case of most interest to the asker is `n = 1`, `m = 3`. The asker uses that these groups are
simple, and recalls that by S. Hurtado's work every homomorphism is continuous and a nontrivial
homomorphism can exist only if `m ≥ n`, and that by a theorem of K. Mann there is no nontrivial
homomorphism from `Diff S^{2k-1}` to the diffeomorphism group of a ball. R. Budney comments that
he does not know of any such maps. Since the identity is a nontrivial homomorphism when `n = m`,
the question concerns `n < m`. `main` states the affirmative answer: for some `0 < n < m` there is
a nontrivial homomorphism.

Formalization. The simple group in question is the identity component `Diff₀(Sⁿ)`, the group of
diffeomorphisms smoothly isotopic to the identity. It coincides with the group of orientation
preserving diffeomorphisms for `n ≤ 3`. In general it is used here because the full group of
orientation preserving diffeomorphisms surjects onto the group of homotopy spheres `Θ_{n+1}`,
which is nontrivial for instance when `n = 6`, and composing with a finite group of rotations
would give trivial examples. Any homomorphism from the perfect group `Diff₀(Sⁿ)` to `Diff(Sᵐ)`
lands in `Diff₀(Sᵐ)`, because `π₀ Diff(Sᵐ)` is solvable (an extension of `ℤ/2` by the abelian
group `π₀ Diff_∂(Dᵐ)`). `Sⁿ` is the unit sphere of
`EuclideanSpace ℝ (Fin (n + 1))`. A family `F t` of permutations of `Sⁿ` is a smooth isotopy if
`(t, x) ↦ F t x` and `(t, x) ↦ (F t)⁻¹ x` extend to smooth maps on the open set
`ℝ × (ℝⁿ⁺¹ \ {0})`, which is equivalent to smoothness on `ℝ × Sⁿ`. A homomorphism
`Diff₀(Sⁿ) → Diff₀(Sᵐ)` is a map of permutation groups that sends `Diff₀(Sⁿ)` into `Diff₀(Sᵐ)`
and is multiplicative on `Diff₀(Sⁿ)`. It is nontrivial if some element is not sent to the
identity.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_497847

open scoped ContDiff

abbrev Sphere (n : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

def IsSmoothIsotopy {n : ℕ} (F : ℝ → Equiv.Perm (Sphere n)) : Prop :=
  (∃ Φ : ℝ × EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
    ContDiffOn ℝ ∞ Φ {p | p.2 ≠ 0} ∧
      ∀ (t : ℝ) (x : Sphere n), Φ (t, (x : EuclideanSpace ℝ (Fin (n + 1)))) =
        ((F t x : Sphere n) : EuclideanSpace ℝ (Fin (n + 1)))) ∧
  ∃ Ψ : ℝ × EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
    ContDiffOn ℝ ∞ Ψ {p | p.2 ≠ 0} ∧
      ∀ (t : ℝ) (x : Sphere n), Ψ (t, (x : EuclideanSpace ℝ (Fin (n + 1)))) =
        (((F t).symm x : Sphere n) : EuclideanSpace ℝ (Fin (n + 1)))

def InDiffZero {n : ℕ} (f : Equiv.Perm (Sphere n)) : Prop :=
  ∃ F : ℝ → Equiv.Perm (Sphere n), IsSmoothIsotopy F ∧ F 0 = 1 ∧ F 1 = f

theorem main : ∃ n m : ℕ, 0 < n ∧ n < m ∧
    ∃ φ : Equiv.Perm (Sphere n) → Equiv.Perm (Sphere m),
      (∀ f, InDiffZero f → InDiffZero (φ f)) ∧
      (∀ f g, InDiffZero f → InDiffZero g → φ (f * g) = φ f * φ g) ∧
      ∃ f, InDiffZero f ∧ φ f ≠ 1 := by
  sorry

end OMA.S_mo_497847
