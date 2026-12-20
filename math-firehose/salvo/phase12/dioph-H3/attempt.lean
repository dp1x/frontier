import OMAReductions.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H2_R1

/-!
Attempt at the step target
`OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H2_R1.H3`.

Status: NOT completed. See `notes.md` next to this file.

Everything below is fully proved, with no placeholders and no extra assumptions:

* `five_subset_four`: an integral Diophantine 5-tuple restricts to an
  integral Diophantine 4-tuple on any subset.
* `not_large_of_euler_identity`: if the Euler extension identity
  `(d - (a + b + c + 2abc))^2 = 4(rst)^2` holds for an extension `d` of the
  triple `{a, b, c}`, then `d` cannot exceed the regular extension
  `d+ = a + b + c + 2abc + 2rst`.
* `h3_of_euler_identity`: `H3` follows from the Euler extension identity
  for every Diophantine quadruple.

The Euler extension identity is exactly the strong Diophantine quintuple
conjecture (Conjecture 2.1 in Dujella's survey). It is open in general; in
the quintuple case it is implied by Fujita's theorem. Neither is
formalized at the pin, so the target itself is not proved here.
-/

namespace OMA

open DiophantineTuple

private theorem five_subset_four {a b c d e : ℕ}
    (h : IsIntegralDiophantineTuple ({a, b, c, d, e} : Finset ℕ)) :
    IsIntegralDiophantineTuple ({a, b, c, d} : Finset ℕ) := by
  have hsub : ({a, b, c, d} : Finset ℕ) ⊆ {a, b, c, d, e} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  exact ⟨fun x hx => h.1 x (hsub hx),
    fun x hx y hy hxy => h.2 x (hsub hx) y (hsub hy) hxy⟩

private theorem not_large_of_euler_identity {a b c d r s t : ℕ}
    (hlarge : a + b + c + 2 * a * b * c + 2 * r * s * t < d)
    (hid : (d - (a + b + c + 2 * a * b * c)) ^ 2 = 4 * (r * s * t) ^ 2) : False := by
  have hle : a + b + c + 2 * a * b * c ≤
      a + b + c + 2 * a * b * c + 2 * r * s * t := Nat.le_add_right _ _
  have hSle : a + b + c + 2 * a * b * c ≤ d := by omega
  have hgt : 2 * r * s * t < d - (a + b + c + 2 * a * b * c) := by omega
  have hcast : ((d - (a + b + c + 2 * a * b * c) : ℕ) : ℤ) =
      (d : ℤ) - ((a : ℤ) + b + c + 2 * a * b * c) := by
    rw [Nat.cast_sub hSle]
    push_cast
    ring
  have hgtZ : (2 : ℤ) * ((r : ℤ) * s * t) <
      (d : ℤ) - ((a : ℤ) + b + c + 2 * a * b * c) := by
    have h : ((2 * r * s * t : ℕ) : ℤ) <
        ((d - (a + b + c + 2 * a * b * c) : ℕ) : ℤ) := by
      exact_mod_cast hgt
    rw [hcast] at h
    push_cast at h
    linarith only [h]
  have hidZ : ((d : ℤ) - ((a : ℤ) + b + c + 2 * a * b * c)) ^ 2 =
      4 * ((r : ℤ) * s * t) ^ 2 := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) hid
    push_cast at h
    rw [hcast] at h
    exact h
  have hx2 : (0 : ℤ) < ((d : ℤ) - ((a : ℤ) + b + c + 2 * a * b * c)) -
      2 * ((r : ℤ) * s * t) := by
    linarith only [hgtZ]
  have hy0 : (0 : ℤ) ≤ (r : ℤ) * s * t := by positivity
  have hprod : (0 : ℤ) <
      (((d : ℤ) - ((a : ℤ) + b + c + 2 * a * b * c)) - 2 * ((r : ℤ) * s * t)) *
      (((d : ℤ) - ((a : ℤ) + b + c + 2 * a * b * c)) + 2 * ((r : ℤ) * s * t)) :=
    mul_pos hx2 (by linarith only [hx2, hy0])
  nlinarith only [hprod, hidZ]

/-- `H3` follows from the Euler extension identity for Diophantine quadruples.

The hypothesis `hext` says: for a quadruple `a < b < c < d` with square-root
witnesses `r, s, t` of the base triple, the Euler identity
`(d - (a + b + c + 2abc))^2 = 4(rst)^2` holds. This is not provable from the
pairwise square conditions alone; it is Conjecture 2.1 of Dujella's survey. -/
theorem h3_of_euler_identity
    (hext : ∀ a b c d r s t : ℕ, 0 < a → a < b → b < c → c < d →
      a * b + 1 = r ^ 2 → a * c + 1 = s ^ 2 → b * c + 1 = t ^ 2 →
      IsSquare (a * d + 1) → IsSquare (b * d + 1) → IsSquare (c * d + 1) →
      (d - (a + b + c + 2 * a * b * c)) ^ 2 = 4 * (r * s * t) ^ 2) :
    OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H2_R1.H3 := by
  intro a b c d e r s t z d_minus ha hab hb hr2 hz hab1 hac1 hbc1 hcd1 hstrict hlarge
    hce hdmpos hdmlt hdmtup h4 h3 h5
  have hbc : b < c := by omega
  have hcS : c ≤ a + b + c + 2 * a * b * c := by
    have h1 : c ≤ a + b + c := Nat.le_add_left c (a + b)
    exact h1.trans (Nat.le_add_right _ _)
  have hSd : a + b + c + 2 * a * b * c < d := by
    have hle : a + b + c + 2 * a * b * c ≤
        a + b + c + 2 * a * b * c + 2 * r * s * t := Nat.le_add_right _ _
    omega
  have hcd : c < d := by omega
  have hpair : ∀ x ∈ ({a, b, c, d, e} : Finset ℕ), ∀ y ∈ ({a, b, c, d, e} : Finset ℕ),
      x ≠ y → IsSquare (x * y + 1) := h5.2
  have had : IsSquare (a * d + 1) := hpair a (by simp) d (by simp) (by omega)
  have hbd : IsSquare (b * d + 1) := hpair b (by simp) d (by simp) (by omega)
  have hcdsq : IsSquare (c * d + 1) := hpair c (by simp) d (by simp) (by omega)
  exact not_large_of_euler_identity hlarge
    (hext a b c d r s t ha hab hbc hcd hab1 hac1 hbc1 had hbd hcdsq)

end OMA
