import Mathlib

/-!
# The I3322 Tsirelson bound and the Pál–Vértesi sequence

Source: https://mathoverflow.net/questions/243624
Credit: @Rekkonnect

The source asks for an analytic expression for the Tsirelson bound of the I3322 Bell inequality.
It records the Pál–Vértesi conjecture that the bound is the limit of the sequence
`a_n = max_{c_i ∈ [0,1]} λ_max(M_n(c))`, where `M_n` is the explicit tridiagonal matrix displayed
in the question.  The accompanying paper (Pál and Vértesi, arXiv:1006.3032, Phys. Rev. A 82,
022116) defines the I3322 expression and its finite-dimensional quantum values.

This file defines the standard objects explicitly:

* `I3322Coeff` is the coefficient matrix of the I3322 expression
  `-<A2> - <B1> - 2<B2> + <A1B1> + <A1B2> + <A2B1> + <A2B2>
   - <A1B3> + <A2B3> - <A3B1> + <A3B2>`,
  with index `0` reserved for the identity and `1,2,3` for the three settings of each party.
* `quantumValue n` is the Schmidt-form finite-dimensional quantum value from Eq. (5) of the
  paper: a supremum over real `n × n` projection matrices `A μ`, `B ν` and Schmidt coefficients
  `lam_i ≥ 0` with `Σ lam_i^2 = 1`.  The paper allows real Schmidt components; taking them
  non-negative is the standard phase convention.  `tsirelson` is the supremum of `quantumValue n`
  over all finite dimensions.
* `I3322Matrix n c` is exactly the tridiagonal matrix of the question, with the first
  off-diagonal entry `(1/√2)√(1-c_0^2)` and the later entries `(1/2)√(1-c_i^2)`.
  `largestEigenvalue` is the Rayleigh-quotient definition of the largest eigenvalue of a real
  symmetric matrix, and `a n` is the supremum over `c_i ∈ [0,1]`.
* `main` states the Pál–Vértesi limit conjecture in the normalized form
  `lim (a_n - 1) = Tsirelson bound`.  The `-1` is the constant offset between the matrix
  eigenvalue in the question (whose numerical limit is about `1.250875`) and the Bell value in
  the paper (about `0.250875`).
-/

namespace OMA.S_mo_243624

open BigOperators

/-- The I3322 coefficient matrix.  Index `0` is the identity observable; indices `1,2,3` are
the three measurement settings of each party. -/
def I3322Coeff (μ ν : Fin 4) : ℝ := by
  classical
  exact
    if μ.val = 2 ∧ ν.val = 0 then -1
    else if μ.val = 0 ∧ ν.val = 1 then -1
    else if μ.val = 0 ∧ ν.val = 2 then -2
    else if μ.val = 1 ∧ ν.val = 1 then 1
    else if μ.val = 1 ∧ ν.val = 2 then 1
    else if μ.val = 2 ∧ ν.val = 1 then 1
    else if μ.val = 2 ∧ ν.val = 2 then 1
    else if μ.val = 1 ∧ ν.val = 3 then -1
    else if μ.val = 2 ∧ ν.val = 3 then 1
    else if μ.val = 3 ∧ ν.val = 1 then -1
    else if μ.val = 3 ∧ ν.val = 2 then 1
    else 0

/-- The diagonal entry of the Pál–Vértesi matrix at index `i`. -/
noncomputable def i3322Diag (n : ℕ) (c : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  if i.val = 0 then c i - (c i) ^ 2
  else
    c i * c ⟨i.val - 1, by omega⟩ +
      (c i - c ⟨i.val - 1, by omega⟩) / 2

/-- The off-diagonal entry of the Pál–Vértesi matrix at index `i`. -/
noncomputable def i3322Off (n : ℕ) (c : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  if i.val = 0 then (1 / Real.sqrt 2) * Real.sqrt (1 - (c i) ^ 2)
  else (1 / 2) * Real.sqrt (1 - (c i) ^ 2)

/-- The `(n+1) × (n+1)` tridiagonal matrix `M_n(c)` of the question. -/
noncomputable def I3322Matrix (n : ℕ) (c : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j =>
    if i.val = j.val then i3322Diag n c i
    else if i.val + 1 = j.val then i3322Off n c i
    else if j.val + 1 = i.val then i3322Off n c j
    else 0

/-- The Rayleigh quotient `xᵀ M x`. -/
noncomputable def rayleigh {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * M i j * x j

/-- The largest eigenvalue of a real symmetric matrix, via the Rayleigh quotient over the unit
sphere.  (`I3322Matrix` is symmetric by construction.) -/
noncomputable def largestEigenvalue {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  sSup {v : ℝ | ∃ x : Fin m → ℝ, (∑ i, (x i) ^ 2 = 1) ∧ v = rayleigh M x}

/-- The Pál–Vértesi sequence `a_n = max_{c_i ∈ [0,1]} λ_max(M_n(c))`. -/
noncomputable def a (n : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ c : Fin (n + 1) → ℝ,
    (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧ v = largestEigenvalue (I3322Matrix n c)}

/-- The finite-dimensional Schmidt-form quantum value of the I3322 expression. -/
noncomputable def quantumValue (n : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ (A B : Fin 4 → Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
    (A 0 = 1) ∧ (B 0 = 1) ∧
      (∀ μ, (A μ).IsHermitian) ∧ (∀ ν, (B ν).IsHermitian) ∧
      (∀ μ, A μ * A μ = A μ) ∧ (∀ ν, B ν * B ν = B ν) ∧
      (∀ i, 0 ≤ lam i) ∧ (∑ i, (lam i) ^ 2 = 1) ∧
      v = ∑ μ, ∑ ν, I3322Coeff μ ν *
        (∑ i, ∑ j, A μ i j * B ν i j * lam i * lam j)}

/-- The Tsirelson bound: the supremum of the finite-dimensional quantum values. -/
noncomputable def tsirelson : ℝ := sSup (Set.range quantumValue)

/-- The Pál–Vértesi conjecture: the sequence `a_n`, shifted by the constant offset `1`, tends to
the I3322 Tsirelson bound. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => a n - 1) Filter.atTop (nhds tsirelson) := by
  sorry

end OMA.S_mo_243624
