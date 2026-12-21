import Mathlib
/-! # Representation of elements in affinoid algebra
https://mathoverflow.net/questions/270682

Counterexample family: take p=1+b²x and f=∑ bⁿxⁿ in the one-variable Tate algebra.
Since p is a unit with inverse ∑(-b²x)ⁿ, substitution y=p⁻¹ identifies the affinoid with the disc. We rule out even coefficientwise convergence of the proposed Laurent expansion. `coeffZ i n` is the integral coefficient of Tⁿ in (1+T)^i (negative binomial formula).
-/
namespace OMA.S_mo_270682
open Filter Topology
 def coeffZ : ℤ → ℕ → ℤ
 | .ofNat k, n => Nat.choose k n
 | .negSucc k, n => (-1 : ℤ)^n * Nat.choose (k+n) n
 theorem main : ∀ (K : Type*) [NormedField K] [CompleteSpace K] [IsAlgClosed K] [IsUltrametricDist K] (b : K), b ≠ 0 → ‖b‖ < 1 → ¬ ∃ a : ℤ → K, Tendsto a cofinite (𝓝 0) ∧ ∀ n : ℕ, HasSum (fun i => a i * (coeffZ i n : K) * (b^2)^n) (b^n) := by sorry
end OMA.S_mo_270682
