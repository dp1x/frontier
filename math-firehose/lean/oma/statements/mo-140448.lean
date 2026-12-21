import Mathlib

/-!
# A polynomial with nonzero derivative has finitely many critical points

Source: https://mathoverflow.net/questions/140448
Credit: @vince-gonzalez

The post asks a series of questions about dessins d'enfants, the trees among them, and the Shabat
polynomials that realize them as coverings of the projective line unramified outside three points.

Formalized here is the finiteness that the definition of a Shabat polynomial rests on: if the
derivative of a complex polynomial is not the zero polynomial, its set of roots is finite. Those
roots are the critical points of the polynomial, and a Shabat polynomial is one whose critical
values number at most two, a condition that only makes sense because there are finitely many
critical points to take values at.

NOT captured: dessins d'enfants, Riemann surfaces and their genus, coverings of the projective line,
ramification, black and white vertices, trees, and the questions about Shabat polynomials the post
goes on to ask.
-/

namespace OMA.S_mo_140448

theorem main : ∀ (p : Polynomial ℂ), Polynomial.derivative p ≠ 0 →
    {z : ℂ | (Polynomial.derivative p).IsRoot z}.Finite := by
  sorry

end OMA.S_mo_140448
