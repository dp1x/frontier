import FormalConjectures.OEIS.«71524»

/-!
# Partial attempt at the generalized Sun determinant conjecture (OEIS A071524)

The target is `OeisA71524.conjecture2`: for every `m : ℕ` the determinant
`generalDet m n` is nonzero for all sufficiently large `n`.

What this file proves:

* `generalDet_eq_det_generalMatrix`: `generalDet` is the determinant of the
  explicitly written matrix `generalMatrix`.
* `a_eq_generalDet_one`: the original sequence `a` is the case `m = 1`, so the
  target generalizes the open conjecture1.
* `generalDet_zero` and `generalDet_one`: the values at `n = 0` and `n = 1`.
* `generalMatrix_diag`: the diagonal of the matrix is `1` at `(0,0)` and `0`
  everywhere else.

What is missing: any argument that the determinant is nonzero for large `n`.
For `m ≥ 1` the matrix is supported on pairs of opposite parity plus the
single entry `(0,0)`; for even `n` this formally gives
`generalDet m n = ± (det of a square submatrix) ^ 2`, but showing that the
submatrix is nonsingular is a statement about primes of the form
`x ^ (2 ^ m) + y ^ (2 ^ m)` which is at least as hard as conjecture1.
-/

namespace OeisA71524

/-- The matrix whose determinant is `generalDet`. -/
def generalMatrix (m n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  if ((i.val + 1) ^ (2 ^ m) + (j.val + 1) ^ (2 ^ m)).Prime then 1 else 0

/-- `generalDet` is the determinant of `generalMatrix`. -/
theorem generalDet_eq_det_generalMatrix (m n : ℕ) :
    generalDet m n = (generalMatrix m n).det := rfl

/-- The case `m = 1` of `generalDet` is the original sequence `a`. -/
theorem a_eq_generalDet_one (n : ℕ) : a n = generalDet 1 n := rfl

/-- The determinant of the empty matrix is `1`. -/
theorem generalDet_zero (m : ℕ) : generalDet m 0 = 1 := by
  simp [generalDet]

/-- The `1 x 1` determinant is `1`, since the only entry is
`1 ^ (2 ^ m) + 1 ^ (2 ^ m) = 2`, which is prime. -/
theorem generalDet_one (m : ℕ) : generalDet m 1 = 1 := by
  simp [generalDet, Matrix.det_fin_one, Nat.prime_two]

/-- The diagonal entry at `i` is `1` for `i = 0` and `0` otherwise. For `i ≠ 0`
it equals `2 * (i + 1) ^ (2 ^ m)` with `2 ≤ (i + 1) ^ (2 ^ m)`, an even
number larger than `2`. -/
theorem generalMatrix_diag (m n : ℕ) (i : Fin n) :
    generalMatrix m n i i = if i.val = 0 then 1 else 0 := by
  by_cases hi : i.val = 0
  · simp [generalMatrix, hi, Nat.prime_two]
  · have hK : 2 ≤ (i.val + 1) ^ (2 ^ m) := by
      have h := Nat.one_lt_pow (pow_ne_zero m (by norm_num : (2 : ℕ) ≠ 0))
        (by omega : 1 < i.val + 1)
      omega
    have hnp : ¬ ((i.val + 1) ^ (2 ^ m) + (i.val + 1) ^ (2 ^ m)).Prime := by
      rw [← two_mul]
      exact Nat.not_prime_of_dvd_of_lt (dvd_mul_right 2 _) le_rfl (by omega)
    simp only [generalMatrix]
    rw [if_neg hnp, if_neg hi]

end OeisA71524

/-!
## Intended final declaration (not present)

  theorem OMA.solution : type_of% @OeisA71524.conjecture2 := by ...

is intentionally absent: no proof of eventual nonvanishing is known here.
-/

-- INCOMPLETE: no proof that generalDet m n is eventually nonzero for any m; the case m = 1 is exactly the open conjecture1 of Zhi-Wei Sun.
