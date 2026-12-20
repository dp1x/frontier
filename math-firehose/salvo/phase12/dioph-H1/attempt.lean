import OMAReductions.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H2_R1

/-!
# Partial attempt at `OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H2_R1.H1`

Status: **partial**. The full target is not proved; see `notes.md`.

`H1` is the Euler branch (`c = a + b + 2 * r`) of the reduction
`DiophantineTuple.noIntegralDiophantineFiveTuple.R1.H2.R1`, with an irregular
fourth element `d ≠ 4 * r * (a + r) * (b + r)`. Assuming `{a, b, c, d, e}` is a
Diophantine tuple, the target needs the unique-extension property of the triple
`{a, b, c}` above its maximum, i.e. `HasUniqueExtension a b c` (the strong
Diophantine 5-tuple conjecture, open at the pin).

Proved in this file:

* `euler_ac`, `euler_bc`: in the Euler branch `a + r` and `b + r` are square
  roots of `a * c + 1` and `b * c + 1`.
* `regularExtension_euler`: in the Euler branch
  `regularExtension a b c = 4 * r * (a + r) * (b + r)`.
* `regularity_identity`: the arithmetic identity
  `(a + b - c - d) ^ 2 - 4 * (a * b + 1) * (c * d + 1)
     = d * (d - 4 * r * (a + r) * (b + r))`,
  so a quadruple containing the Euler triple is regular exactly when
  `d = 4 * r * (a + r) * (b + r)`.
* `solution_of_hasUniqueExtensionOfForall`: `H1` follows from
  `∀ a b c, HasUniqueExtension a b c`.

No `OMA.solution` is claimed: the missing input is exactly the open
unique-extension property, not a tactic-level gap.
-/

namespace OMA.dioph_H1_attempt

open DiophantineTuple

/-- Euler branch: `a + r` is a square root of `a * c + 1`. -/
theorem euler_ac (a b c r : ℕ) (hc : c = a + b + 2 * r) (hr : a * b + 1 = r ^ 2) :
    a * c + 1 = (a + r) ^ 2 := by
  rw [hc]
  nlinarith only [hr]

/-- Euler branch: `b + r` is a square root of `b * c + 1`. -/
theorem euler_bc (a b c r : ℕ) (hc : c = a + b + 2 * r) (hr : a * b + 1 = r ^ 2) :
    b * c + 1 = (b + r) ^ 2 := by
  rw [hc]
  nlinarith only [hr]

/-- Euler branch: the regular extension of `{a, b, c}` is
`4 * r * (a + r) * (b + r)`. -/
theorem regularExtension_euler (a b c r : ℕ) (hc : c = a + b + 2 * r)
    (hr : a * b + 1 = r ^ 2) :
    regularExtension a b c = 4 * r * (a + r) * (b + r) := by
  unfold regularExtension
  have hs : a * c + 1 = (a + r) ^ 2 := euler_ac a b c r hc hr
  have ht : b * c + 1 = (b + r) ^ 2 := euler_bc a b c r hc hr
  have hprod : (a * b + 1) * (a * c + 1) * (b * c + 1) =
      (r * (a + r) * (b + r)) * (r * (a + r) * (b + r)) := by
    rw [hr, hs, ht]
    ring
  rw [hprod, Nat.sqrt_eq, hc]
  nlinarith only [hr]

/-- Regularity criterion in the Euler branch, stated over `ℤ` to avoid
truncated subtraction. When `c * d + 1 = z ^ 2`, the left-hand side is
`(a + b - c - d) ^ 2 - (2 * r * z) ^ 2`, so it vanishes exactly for the regular
extension `d = 4 * r * (a + r) * (b + r)`. -/
theorem regularity_identity (a b c d r : ℕ) (hc : c = a + b + 2 * r)
    (hr : a * b + 1 = r ^ 2) :
    ((a : ℤ) + b - c - d) ^ 2 - 4 * ((a : ℤ) * b + 1) * ((c : ℤ) * d + 1) =
      (d : ℤ) * ((d : ℤ) - 4 * (r : ℤ) * ((a : ℤ) + r) * ((b : ℤ) + r)) := by
  have hrZ : (a : ℤ) * b + 1 = (r : ℤ) ^ 2 := by exact_mod_cast hr
  have hcZ : (c : ℤ) = (a : ℤ) + b + 2 * r := by exact_mod_cast hc
  rw [hcZ]
  push_cast
  nlinarith only [hrZ]

/-- `H1` follows from the strong Diophantine 5-tuple conjecture in the form
`∀ a b c, HasUniqueExtension a b c`. -/
theorem solution_of_hasUniqueExtensionOfForall
    (hreg : ∀ a b c : ℕ, HasUniqueExtension a b c) :
    OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H2_R1.H1 := by
  intro a b c d e r z ha hab hb hr2 hz habr hcd hc hd hdne he h4 h3 hT
  have hsub4 : ({a, b, c, d} : Finset ℕ) ⊆ {a, b, c, d, e} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  have h4t : IsIntegralDiophantineTuple {a, b, c, d} :=
    isDiophantineTuple_of_subset (R := ℕ) _ _ hT hsub4
  have hmax : max a (max b c) < d := by
    have hac : a < d := by omega
    have hbc : b < d := by omega
    have hclt : c < d := by omega
    rw [max_lt_iff, max_lt_iff]
    exact ⟨hac, hbc, hclt⟩
  have htriple := hreg a b c
  unfold HasUniqueExtension at htriple
  obtain ⟨-, huniq⟩ := htriple
  have hd_eq : d = regularExtension a b c := huniq d h4t hmax
  have hval : regularExtension a b c = 4 * r * (a + r) * (b + r) :=
    regularExtension_euler a b c r hc habr
  exact hdne (hd_eq.trans hval)

end OMA.dioph_H1_attempt
