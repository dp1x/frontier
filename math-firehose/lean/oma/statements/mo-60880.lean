import Mathlib

/-!
Source: https://mathoverflow.net/questions/60880

The post asks for a lower bound k⁻ᵋ for the short absolute first moment on the central line
of a normalized weight-k Hecke eigenform on SL₂(ℤ). The eigenform condition is the standard
Hecke relation on Fourier coefficients. The Mellin formula evaluates the analytic continuation
at the classical central line, whose real part is k/2.
-/

namespace OMA.S_mo_60880

open scoped BigOperators MatrixGroups

noncomputable def coeff (k n : ℕ) (f : CuspForm 𝒮ℒ (k : ℤ)) : ℂ :=
  (UpperHalfPlane.qExpansion 1 f).coeff n

def NormalizedEigenform (k : ℕ) (f : CuspForm 𝒮ℒ (k : ℤ)) : Prop :=
  coeff k 1 f = 1 ∧ ∀ m n : ℕ, 0 < m → 0 < n →
    coeff k m f * coeff k n f =
      ∑ d ∈ (Nat.gcd m n).divisors, (d : ℂ) ^ (k - 1) * coeff k (m * n / d ^ 2) f

noncomputable def vertical (k : ℕ) (f : CuspForm 𝒮ℒ (k : ℤ)) (y : ℝ) : ℂ :=
  if hy : 0 < y then f ⟨(y : ℂ) * Complex.I, by simpa [Complex.mul_im] using hy⟩ else 0

noncomputable def centralValue (k : ℕ) (f : CuspForm 𝒮ℒ (k : ℤ)) (t : ℝ) : ℂ :=
  let s : ℂ := (k : ℂ) / 2 + (t : ℂ) * Complex.I
  (2 * (Real.pi : ℂ)) ^ s * mellin (vertical k f) s / Complex.Gamma s

theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K,
      ∀ f : CuspForm 𝒮ℒ (k : ℤ), NormalizedEigenform k f →
        C * (k : ℝ) ^ (-ε) ≤ ∫ t in (-1 : ℝ)..1, ‖centralValue k f t‖ := by
  sorry

end OMA.S_mo_60880
