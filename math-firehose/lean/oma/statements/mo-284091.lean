import Mathlib

/-!
# Fourth-power classes of reduced binary quadratic forms with small leading coefficient

Source: https://mathoverflow.net/questions/284091/distribution-of-elements-in-ideal-class-groups-of-imaginary-quadratic-orders

For negative discriminant `-d`, consider the proper classes represented by
primitive reduced positive definite forms with leading coefficient `a < X^(1/4)`.
The question compares the number of distinct fourth powers of these classes with
the number of classes divided by the size of the full 4-torsion subgroup.
Here the comparison on average is the asymptotic equivalence after summing
the two counts over `1 ≤ d ≤ X`.

The proper class of `(a,b,c)` is represented by the ideal with ℤ-basis
`a, (-b + √(-d))/2` in the quadratic order of discriminant `-d`.
The fourth-power relation compares the fourth powers of these ideals up to
multiplication by a unit of the ambient quadratic field.
-/

namespace OMA.S_mo_284091

open scoped Pointwise

/-- An integral binary quadratic form written as `a x² + b xy + c y²`. -/
structure BinaryForm where
  a : ℤ
  b : ℤ
  c : ℤ

/-- The canonical reduced primitive forms of discriminant `-d`. -/
def ReducedForm (d : ℕ) :=
  {f : BinaryForm //
    0 < f.a ∧ |f.b| ≤ f.a ∧ f.a ≤ f.c ∧
    ((|f.b| = f.a ∨ f.a = f.c) → 0 ≤ f.b) ∧
    f.b ^ 2 - 4 * f.a * f.c = -(d : ℤ) ∧
    f.a.natAbs.gcd (f.b.natAbs.gcd f.c.natAbs) = 1}

abbrev QuadraticField (d : ℕ) := QuadraticAlgebra ℚ (-(d : ℚ)) 0

/-- The ideal attached to a reduced form, viewed as an integral lattice in the field. -/
noncomputable def formIdeal {d : ℕ} (f : ReducedForm d) :
    Submodule ℤ (QuadraticField d) :=
  Submodule.span ℤ
    {⟨(f.1.a : ℚ), 0⟩, ⟨-(f.1.b : ℚ) / 2, 1 / 2⟩}

/-- The order of discriminant `-d`, with the second basis element chosen by parity. -/
noncomputable def quadraticOrder (d : ℕ) : Submodule ℤ (QuadraticField d) :=
  Submodule.span ℤ
    {1, ⟨((d % 2 : ℕ) : ℚ) / 2, 1 / 2⟩}

/-- Two fractional ideals represent the same class if they differ by a field scalar. -/
def SameClass {d : ℕ} (I J : Submodule ℤ (QuadraticField d)) : Prop :=
  ∃ u : (QuadraticField d)ˣ, I = (u : QuadraticField d) • J

/-- The cardinality of the kernel of fourth powering in the full class group. -/
noncomputable def fourTorsionCount (d : ℕ) : ℕ :=
  Nat.card {f : ReducedForm d // SameClass (formIdeal f ^ 4) (quadraticOrder d)}

/-- Reduced classes whose leading coefficient is less than the fourth root of `X`. -/
def SmallForm (d X : ℕ) :=
  {f : ReducedForm d // f.1.a.natAbs ^ 4 < X}

/-- Distinct fourth powers among the small reduced classes. -/
noncomputable def fourthPowerCount (d X : ℕ) : ℕ :=
  Nat.card (Quot fun f g : SmallForm d X => SameClass (formIdeal f.1 ^ 4) (formIdeal g.1 ^ 4))

open Filter Asymptotics in
theorem main :
    (fun X : ℕ => ∑ d ∈ Finset.Icc 1 X, (fourthPowerCount d X : ℝ))
      ~[atTop]
    (fun X : ℕ => ∑ d ∈ Finset.Icc 1 X, (Nat.card (SmallForm d X) : ℝ) / fourTorsionCount d) := by
  sorry

end OMA.S_mo_284091
