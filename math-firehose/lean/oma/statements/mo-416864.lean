import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Density of Szpiro ratios for semistable elliptic curves over ℚ

Source: https://mathoverflow.net/questions/416864/semi-stable-elliptic-curves-and-szpiro-ratios
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

The integral Weierstrass equation is minimal at every prime. Semistability
means that every local reduction is good or multiplicative, so the conductor
is the product of the distinct primes dividing the minimal discriminant.
The five coefficients allow a minimal integral equation at 2 and 3. The
corresponding curve over ℚ can equally be presented in short Weierstrass form.
-/

namespace OMA.S_mo_416864

open scoped BigOperators

noncomputable section

def IsSemistableMinimalModel (W : WeierstrassCurve ℤ) : Prop :=
  W.Δ ≠ 0 ∧ ∀ (p : ℕ) (hp : p.Prime),
    letI : Fact p.Prime := ⟨hp⟩
    let Wp : WeierstrassCurve ℚ_[p] := W.map (Int.castRingHom ℚ_[p])
    Wp.HasGoodReduction ℤ_[p] ∨ Wp.HasMultiplicativeReduction ℤ_[p]

def semistableConductor (W : WeierstrassCurve ℤ) : ℕ :=
  ∏ p ∈ W.Δ.natAbs.primeFactors, p

def szpiroRatio (W : WeierstrassCurve ℤ) : ℝ :=
  Real.log (W.Δ.natAbs : ℝ) / Real.log (semistableConductor W : ℝ)

theorem main : Set.Icc (1 : ℝ) 6 ⊆
    closure {r : ℝ | ∃ W : WeierstrassCurve ℤ, IsSemistableMinimalModel W ∧
      1 < semistableConductor W ∧ szpiroRatio W = r} := by
  sorry

end

end OMA.S_mo_416864
