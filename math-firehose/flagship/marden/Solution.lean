import Solution.Marden.Main

/-- Root-namespace wrapper matching the locked `Challenge.lean` declaration. -/
theorem marden_theorem (z₁ z₂ z₃ : ℂ)
    (hNonCol : ((z₂ - z₁) * star (z₃ - z₁)).im ≠ 0) :
    ∃ f₁ f₂ : ℂ,
      let p : Polynomial ℂ :=
        (Polynomial.X - Polynomial.C z₁) * (Polynomial.X - Polynomial.C z₂) *
        (Polynomial.X - Polynomial.C z₃)
      p.derivative = Polynomial.C (3 : ℂ) *
        (Polynomial.X - Polynomial.C f₁) * (Polynomial.X - Polynomial.C f₂) ∧
      IsSteinerInellipseFoci z₁ z₂ z₃ f₁ f₂ := by
  exact Marden.marden_theorem z₁ z₂ z₃ hNonCol
