import OMAStatements.S_mo_121010

/-!
# Reduction of mo-121010 via Wilkie's theorem (1996) and exponential extensions

Separates the question of whether an o-minimal expansion of the real field admits
a trans-exponential definable function into two distinct theorems/questions:
* H1: Wilkie's theorem (1996, J. Amer. Math. Soc. 9, 1051-1094): the real field
  admits an o-minimal expansion D0 in which Real.exp is definable;
* H2: every o-minimal expansion D0 of the real field defining Real.exp extends
  to an o-minimal expansion D defining a trans-exponential function f (the open
  question on MathOverflow 121010, equivalent to the target by Miller's dichotomy
  theorem of 1994, since any non-polynomially-bounded o-minimal expansion of the
  real field defines Real.exp).
-/

namespace OMA.R_mo_121010_R1

open OMA.S_mo_121010

/-- Wilkie's theorem (1996): the real field admits an o-minimal expansion defining Real.exp. -/
def H1 : Prop :=
  ∃ D0 : ∀ n : ℕ, Set (Set (Fin n → ℝ)),
    IsExpansionOfRealField D0 ∧ IsOMinimal D0 ∧
    {x : Fin 2 → ℝ | Real.exp (x 0) = x 1} ∈ D0 2

/-- Every o-minimal expansion of the real field defining Real.exp extends to an o-minimal
expansion defining a trans-exponential function (MO 121010, via Miller 1994). -/
def H2 : Prop :=
  ∀ D0 : ∀ n : ℕ, Set (Set (Fin n → ℝ)),
    IsExpansionOfRealField D0 → IsOMinimal D0 →
    {x : Fin 2 → ℝ | Real.exp (x 0) = x 1} ∈ D0 2 →
    ∃ (D : ∀ n : ℕ, Set (Set (Fin n → ℝ))) (f : ℝ → ℝ),
      (∀ n : ℕ, D0 n ⊆ D n) ∧
      IsExpansionOfRealField D ∧ IsOMinimal D ∧
      {x : Fin 2 → ℝ | f (x 0) = x 1} ∈ D 2 ∧
      ∀ k : ℕ, ∀ᶠ t in Filter.atTop, Real.exp^[k] t < f t

theorem main : H1 → H2 → type_of% @OMA.S_mo_121010.main := by
  intro h1 h2
  obtain ⟨D0, hE, hO, hExp⟩ := h1
  obtain ⟨D, f, _, hE', hO', hG, hF⟩ := h2 D0 hE hO hExp
  exact ⟨D, f, hE', hO', hG, hF⟩

end OMA.R_mo_121010_R1
