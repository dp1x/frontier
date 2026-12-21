import Mathlib

/-!
# Philosophy behind Zhang's 2022 preprint on the Landau–Siegel zero

Source: https://mathoverflow.net/questions/434583
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

The source asks for a high-level overview of the strategy of Zhang's November
2022 preprint "Discrete mean estimates and the Landau-Siegel zero"
(arXiv:2211.02515). As described there: an abnormally small value of an
`L`-function at `s = 1` (equivalently a Landau-Siegel zero near `s = 1`) is
claimed to influence the zeros of other `L`-functions, forcing them onto the
critical line and into very regular spacing — the Deuring-Heilbronn
phenomenon, claimed earlier by Montgomery and Heath-Brown and proved in full
by Conrey-Iwaniec (Acta Arith. 103, 2002), with subsequent comments by
Watkins (2021). Zhang's first part is, as the source observes, similar to
Conrey-Iwaniec in lower bounding the `L`-value by a power of `log D` under a
spacing hypothesis. The rest of the preprint claims that this regular spacing
(the "Alternative Hypothesis", whose exclusion has been a goal for decades,
with partial results by Montgomery for restricted test functions, Katz-Sarnak
in the function field setting, and Odlyzko-Rubinstein numerically) does not
occur, by evaluating discrete means of large-sieve type to obtain a
contradiction if `L(1, χ)` is too small.

Reading choices:

* The question asks for an explanation of strategy rather than asserting a
  precise proposition (two earlier agents on this problem released it for
  exactly this reason), so the target selected here is the pair of precise
  theorems whose strategy the question asks about, Theorems 1 and 2 of the
  preprint: there is an absolute (effectively computable) constant `c₁ > 0`
  with `L(1, χ) > c₁ (log D)^{-2022}` for every real primitive character `χ`
  modulo `D`, and consequently an absolute effectively computable `c₂ > 0`
  with `L(σ, χ) ≠ 0` for `σ > 1 - c₂ (log D)^{-2024}`. Effectivity of the
  constants is documented here and not encoded separately (the statement
  asserts existence of positive real constants). A modulus bound `3 ≤ D` is
  included to avoid degenerate logarithmic edge cases; a nontrivial real
  primitive character has conductor at least `3`.
* Status caveat, from the comments on the source and later reports: the
  preprint's correctness was not established consensus even in November 2022
  (Tao advised postponing public discussion until issues located by readers
  were addressed in a revision; later reports describe a numerical mistake
  and no subsequent confirming revision). The bound claimed is weaker than
  the conjectured `(log D)^{-1}` coming from non-existence of Landau-Siegel
  zeros, so the encoded assertion is the preprint's claimed effective bound,
  not an assertion that its proof has been verified.
* `LFunction χ` is Mathlib's analytically continued Dirichlet `L`-function,
  primitivity is `DirichletCharacter.IsPrimitive` (conductor equal to the
  modulus), and real-valuedness of `χ` is stated pointwise on integers. The
  inequality at `s = 1` is stated for the real part, which is the positive
  real value for a real character.
* This file is the Lean statement only, as required for a formalize task; the
  body of `main` stays `sorry` by design. A proof would require Zhang's
  discrete mean estimates (approximate functional equations, large sieve
  mean values over character families, and the zero-spacing argument),
  none of which exists in Mathlib at the needed strength.
-/

namespace OMA.S_mo_434583

/-- Zhang's claimed main theorems (arXiv:2211.02515, Theorems 1 and 2): there
are absolute constants `c₁, c₂ > 0` such that every real primitive Dirichlet
character `χ` modulo `D ≥ 3` satisfies `L(1, χ) > c₁ (log D)^{-2022}` and
`L(σ, χ) ≠ 0` for all real `σ > 1 - c₂ (log D)^{-2024}`. -/
theorem main :
    ∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧
      ∀ (D : ℕ) [NeZero D] (χ : DirichletCharacter ℂ D), 3 ≤ D → χ.IsPrimitive →
        (∀ n : ℤ, (χ n).im = 0) →
        c1 * (Real.log D) ^ (-2022 : ℤ) <
          (DirichletCharacter.LFunction χ 1).re ∧
        ∀ σ : ℝ, 1 - c2 * (Real.log D) ^ (-2024 : ℤ) < σ →
          DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0 := by
  sorry

end OMA.S_mo_434583
