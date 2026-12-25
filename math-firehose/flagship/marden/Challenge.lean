import Mathlib

/-- The Steiner inellipse of triangle `(z₁, z₂, z₃)` with foci `f₁, f₂` and major-axis
    length `c > ‖f₁ - f₂‖`: the ellipse `{w : ℂ | ‖w - f₁‖ + ‖w - f₂‖ = c}` passes through
    all three side midpoints and is tangent to all three sides (every other point on each
    side line lies strictly outside the ellipse). -/
def IsSteinerInellipseFoci (z₁ z₂ z₃ f₁ f₂ : ℂ) : Prop :=
  ∃ c : ℝ, ‖f₁ - f₂‖ < c ∧
    let m₁ := (z₂ + z₃) / 2
    let m₂ := (z₃ + z₁) / 2
    let m₃ := (z₁ + z₂) / 2
    (‖m₁ - f₁‖ + ‖m₁ - f₂‖ = c) ∧
    (‖m₂ - f₁‖ + ‖m₂ - f₂‖ = c) ∧
    (‖m₃ - f₁‖ + ‖m₃ - f₂‖ = c) ∧
    (∀ t : ℝ, t ≠ 0 → c < ‖m₁ + t • (z₂ - z₃) - f₁‖ + ‖m₁ + t • (z₂ - z₃) - f₂‖) ∧
    (∀ t : ℝ, t ≠ 0 → c < ‖m₂ + t • (z₃ - z₁) - f₁‖ + ‖m₂ + t • (z₃ - z₁) - f₂‖) ∧
    (∀ t : ℝ, t ≠ 0 → c < ‖m₃ + t • (z₁ - z₂) - f₁‖ + ‖m₃ + t • (z₁ - z₂) - f₂‖)

/-- **Marden's theorem (1945).** For any non-collinear triangle `(z₁, z₂, z₃)` in `ℂ`,
    the two roots (counted with multiplicity) of `p'(z)` where `p(z) = (z - z₁)(z - z₂)(z - z₃)`
    are the foci of the triangle's Steiner inellipse. -/
theorem marden_theorem (z₁ z₂ z₃ : ℂ)
    (hNonCol : ((z₂ - z₁) * star (z₃ - z₁)).im ≠ 0) :
    ∃ f₁ f₂ : ℂ,
      let p : Polynomial ℂ :=
        (Polynomial.X - Polynomial.C z₁) * (Polynomial.X - Polynomial.C z₂) *
        (Polynomial.X - Polynomial.C z₃)
      p.derivative = Polynomial.C (3 : ℂ) *
        (Polynomial.X - Polynomial.C f₁) * (Polynomial.X - Polynomial.C f₂) ∧
      IsSteinerInellipseFoci z₁ z₂ z₃ f₁ f₂ := by
  sorry
