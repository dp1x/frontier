import Mathlib

/-!
# Lifting a connected Shimura datum to the semisimple group

Source: https://mathoverflow.net/questions/451125

For a semisimple algebraic group `G` over `ℚ` and a connected Shimura datum `(G,D)`, the
question asks whether the composite of `u ∈ D` with `𝕊 → U₁`, `z ↦ z / conj z`, lifts
through `G_ℝ → Gᵃᵈ_ℝ`. Such a lift for each datum is necessary for the proposed
redefinition using maps `𝕊 → G_ℝ` with SV1–SV3.

We test the asserted lifting property on the connected datum `(SL₂,D)` in Milne,
*Introduction to Shimura Varieties*, Example 4.5
(https://www.jmilne.org/math/xnotes/svi.pdf). In this example `u` sends the square of
a unit complex number to the projective class of its real rotation matrix.
Consequently `u(z / conj z)` is the projective class of the matrix of multiplication
by `z` on `ℂ` as a real vector space. Its complexification represents the two
coordinates of `𝕊(ℂ) = ℂˣ × ℂˣ` by the eigenvalues of `rotationRep`.
All members of `D` are obtained by conjugating by elements of `PGL₂(ℝ)⁺`, which
have real matrix representatives of positive determinant.

The claim below asks for a real algebraic lift for each member of this concrete
datum. A disproof for this datum answers both questions in the negative.
-/

namespace OMA.S_mo_451125

/-- Complex points of the Deligne torus in its two split coordinates. -/
abbrev DelignePoints := ℂˣ × ℂˣ

/-- A matrix representative of the complexified composite `𝕊 → U₁ → PGL₂`.
The basis is the complexification of the real basis `(1, i)`. -/
noncomputable def rotationRep (z : DelignePoints) : Matrix (Fin 2) (Fin 2) ℂ :=
  let s : ℂ := z.1
  let t : ℂ := z.2
  let a := (s + t) / 2
  let b := (t - s) * Complex.I / 2
  !![a, -b; b, a]

/-- Real conjugation on the split complex points of the Deligne torus. -/
noncomputable def realConj (z : DelignePoints) : DelignePoints :=
  (Units.map (starRingEnd ℂ).toMonoidHom z.2, Units.map (starRingEnd ℂ).toMonoidHom z.1)

/-- A regular function on the split torus is a finite Laurent polynomial. -/
def IsLaurent (f : DelignePoints → ℂ) : Prop :=
  ∃ p : (ℤ × ℤ) →₀ ℂ, ∀ z, f z =
    ∑ k ∈ p.support, p k * (↑(z.1 ^ k.1) : ℂ) * (↑(z.2 ^ k.2) : ℂ)

/-- The complex points of a real algebraic lift have Laurent entries, commute with
real conjugation, and agree projectively with the given conjugate of the datum. -/
def IsLift (g : Matrix (Fin 2) (Fin 2) ℝ)
    (h : DelignePoints →* Matrix.SpecialLinearGroup (Fin 2) ℂ) : Prop :=
  let gC := g.map Complex.ofReal
  (∀ i j, IsLaurent (fun z => (h z : Matrix (Fin 2) (Fin 2) ℂ) i j)) ∧
  (∀ z, (h (realConj z) : Matrix (Fin 2) (Fin 2) ℂ) =
    (h z : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ)) ∧
  (∀ z, ∃ c : ℂˣ, (h z : Matrix (Fin 2) (Fin 2) ℂ) * gC =
    (c : ℂ) • (gC * rotationRep z))

theorem main :
    ∀ g : Matrix (Fin 2) (Fin 2) ℝ, 0 < g.det →
      ∃ h : DelignePoints →* Matrix.SpecialLinearGroup (Fin 2) ℂ, IsLift g h := by sorry

end OMA.S_mo_451125
