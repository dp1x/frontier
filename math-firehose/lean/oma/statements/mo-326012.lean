import Mathlib

/-!
# A clarification in the definition of Seidel's absolute Maslov index for a pair of transverse Lagrangians

Source: https://mathoverflow.net/questions/326012
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.

## The question
`(V, β)` is a real symplectic vector space of dimension `2n`; `λ₀, λ₁ : [0,1] → 𝓛(V, β)` are paths
in the Lagrangian Grassmannian with the same starting point and transverse endpoints
`Λ₀ = λ₀(1) ⋔ Λ₁ = λ₁(1)` (the paths of the question live in the `ℤ/N`-cover, but `μ` only depends
on their projections to `𝓛(V, β)`, and every path of `𝓛(V, β)` lifts).  Seidel's absolute index is
`n/2 - μ(λ₀, λ₁) ∈ ℤ/N`, with `μ` the Robbin–Salamon Maslov index of the pair of paths.  The asker
asks why `μ(λ₀, λ₁)` is an integer when `n` is even and a half-odd-integer when `n` is odd, i.e. why
`n/2 - μ(λ₀, λ₁) ∈ ℤ`, for all such paths.

## Encoding
* The Lagrangian Grassmannian gets its standard topology: a path of subspaces is continuous iff the
  orthogonal projections onto them vary continuously (for an auxiliary inner product on `V`; every
  finite-dimensional real space has one and the topology does not depend on it).
* The Robbin–Salamon index of a pair of continuous Lagrangian paths is computed in Lagrangian
  charts (Robbin–Salamon's Localization and Catenation axioms).  Choose `0 = t₀ ≤ … ≤ t_N = 1` and
  Lagrangians `W_j` transverse to `λ₀(s)` and `λ₁(s)` for `s ∈ [t_j, t_{j+1}]`.  For Lagrangians
  `L₀, L₁` transverse to `W`, the chart quadratic form on `L₀` is `Q(x) = β y x`, where `y ∈ L₁`
  is the unique vector with `y - x ∈ W`.  Writing `L_i = Gr(S_i) = {u + S_i u}` over a Lagrangian
  complement `U` of `W`, `Q(u + S₀ u) = β u ((S₀ - S₁) u)`; in Robbin–Salamon coordinates
  (`U = ℝⁿ × 0`, `W = 0 × ℝⁿ`, `L_i = Gr(A_i)`) this is `⟨x, (A₀ - A₁) x⟩`, and the derivative
  of `Q` on `ker Q = L₀ ∩ L₁` is the crossing form `Γ(λ₀) - Γ(λ₁)` of the question, where
  `Γ(λ)(v) = d/dt β v (w t)`.  Then
  `μ(λ₀, λ₁) = Σ_j (½ sign Q_{W_j}(t_{j+1}) - ½ sign Q_{W_j}(t_j))`.
  The signature is `n₊ - n₋`, with `n₊` (resp. `n₋`) the largest dimension of a subspace on which
  the form is positive (resp. negative) definite.
* `main` says that chart subdivisions exist, and that EVERY chart subdivision gives
  `n/2 - μ ∈ ℤ`; so `n/2 - μ(λ₀, λ₁)` is an integer (hence `μ ∈ ℤ` for even `n` and `μ ∈ ½ + ℤ`
  for odd `n`), independently of the paths.
-/

namespace OMA.S_mo_326012

universe u

open Module

section defs

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- `L` is a Lagrangian subspace of `(V, β)`: isotropic and of half dimension. -/
def IsLagrangian (β : LinearMap.BilinForm ℝ V) (L : Submodule ℝ V) : Prop :=
  (∀ x ∈ L, ∀ y ∈ L, β x y = 0) ∧ 2 * finrank ℝ L = finrank ℝ V

/-- A continuous path `[0,1] → 𝓛(V, β)` in the Lagrangian Grassmannian (standard topology: the
orthogonal projections onto the subspaces depend continuously on the parameter). -/
def IsLagrangianPath (β : LinearMap.BilinForm ℝ V) (lam : unitInterval → Submodule ℝ V) :
    Prop :=
  (∀ t, IsLagrangian β (lam t)) ∧ Continuous fun t => (lam t).starProjection

/-- Positive inertia index `n₊` of the chart quadratic form `Q_W(L₀, L₁)` on `L₀`:
`Q(x) = β y x`, where `y ∈ L₁` is the (unique, when `W` is transverse to `L₁`) vector with
`y - x ∈ W`.  It is the largest dimension of a subspace of `L₀` on which `Q` is positive
definite. -/
noncomputable def chartPosIndex (β : LinearMap.BilinForm ℝ V) (W L₀ L₁ : Submodule ℝ V) : ℕ :=
  sSup {d : ℕ | ∃ S : Submodule ℝ V, S ≤ L₀ ∧ finrank ℝ S = d ∧
    ∀ x ∈ S, x ≠ 0 → ∀ y ∈ L₁, y - x ∈ W → 0 < β y x}

/-- Negative inertia index `n₋` of the chart quadratic form `Q_W(L₀, L₁)`. -/
noncomputable def chartNegIndex (β : LinearMap.BilinForm ℝ V) (W L₀ L₁ : Submodule ℝ V) : ℕ :=
  sSup {d : ℕ | ∃ S : Submodule ℝ V, S ≤ L₀ ∧ finrank ℝ S = d ∧
    ∀ x ∈ S, x ≠ 0 → ∀ y ∈ L₁, y - x ∈ W → β y x < 0}

/-- Signature `n₊ - n₋` of the chart quadratic form `Q_W(L₀, L₁)`. -/
noncomputable def chartSignature (β : LinearMap.BilinForm ℝ V) (W L₀ L₁ : Submodule ℝ V) : ℤ :=
  (chartPosIndex β W L₀ L₁ : ℤ) - chartNegIndex β W L₀ L₁

end defs

/-- The data of a subdivision `t 0, t 1, …, t N` of `[0,1]` together with one Lagrangian chart
`W j` for each piece `[t j, t (j+1)]`, `j < N` (values at indices `> N` are irrelevant). -/
structure ChartSubdivision (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  N : ℕ
  t : ℕ → unitInterval
  W : ℕ → Submodule ℝ V

section defs2

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- `D` is a chart subdivision for the pair of paths `(lam₀, lam₁)`: `0 = t 0 ≤ … ≤ t N = 1`,
each `W j` is Lagrangian, and on each piece `[t j, t (j+1)]` both paths stay transverse to
`W j`. -/
def IsChartSubdivision (β : LinearMap.BilinForm ℝ V) (lam₀ lam₁ : unitInterval → Submodule ℝ V)
    (D : ChartSubdivision V) : Prop :=
  D.t 0 = 0 ∧ D.t D.N = 1 ∧ ∀ j < D.N, D.t j ≤ D.t (j + 1) ∧ IsLagrangian β (D.W j) ∧
    ∀ s : unitInterval, D.t j ≤ s → s ≤ D.t (j + 1) →
      IsCompl (D.W j) (lam₀ s) ∧ IsCompl (D.W j) (lam₁ s)

/-- The Robbin–Salamon Maslov index `μ(lam₀, lam₁)` of a pair of Lagrangian paths, computed from
a chart subdivision `D` (Localization + Catenation): on a piece where both paths are transverse
to the chart `W`, `μ = ½ sign Q_W(end) - ½ sign Q_W(start)`. -/
noncomputable def chartMaslov (β : LinearMap.BilinForm ℝ V)
    (lam₀ lam₁ : unitInterval → Submodule ℝ V) (D : ChartSubdivision V) : ℝ :=
  ∑ j ∈ Finset.range D.N,
    ((chartSignature β (D.W j) (lam₀ (D.t (j + 1))) (lam₁ (D.t (j + 1))) : ℝ) -
      chartSignature β (D.W j) (lam₀ (D.t j)) (lam₁ (D.t j))) / 2

end defs2

/-- For every symplectic vector space `(V, β)` of dimension `2n` and all continuous paths
`λ₀, λ₁ : [0,1] → 𝓛(V, β)` with `λ₀(0) = λ₁(0)` and `λ₀(1) ⋔ λ₁(1)`, the Robbin–Salamon index
`μ(λ₀, λ₁)` (computed by any chart subdivision, and such subdivisions exist) satisfies
`n/2 - μ(λ₀, λ₁) ∈ ℤ`. -/
theorem main : ∀ (n : ℕ) (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V], finrank ℝ V = 2 * n →
    ∀ β : LinearMap.BilinForm ℝ V, (∀ x, β x x = 0) → (∀ x, (∀ y, β x y = 0) → x = 0) →
    ∀ lam₀ lam₁ : unitInterval → Submodule ℝ V,
      IsLagrangianPath β lam₀ → IsLagrangianPath β lam₁ →
      lam₀ 0 = lam₁ 0 → IsCompl (lam₀ 1) (lam₁ 1) →
      (∃ D : ChartSubdivision V, IsChartSubdivision β lam₀ lam₁ D) ∧
      ∀ D : ChartSubdivision V, IsChartSubdivision β lam₀ lam₁ D →
        ∃ k : ℤ, (n : ℝ) / 2 - chartMaslov β lam₀ lam₁ D = k := by
  sorry

end OMA.S_mo_326012
