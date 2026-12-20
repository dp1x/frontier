import OMAStatements.S_mse_4782732

/-!
Candidate proof for `OMA.S_mse_4782732.main`: every odd `n` with
`7 ≤ n ≤ 99` is `3 + p + q` for primes `p q`.

The existential is bounded by `n ≤ 99`, so it is decided by kernel
computation over `Fin 100` (no `native_decide`, no `sorry`).

UNVERIFIED locally (local Lean is disabled on this host); kernel check in CI.
-/

open OMA.S_mse_4782732

theorem OMA.solution : type_of% @OMA.S_mse_4782732.main := by
  intro n hlo hhi hn
  have key : ∀ m : Fin 100, m.val % 2 = 1 → 7 ≤ m.val →
      ∃ p q : Fin 100, p.val.Prime ∧ q.val.Prime ∧
        m.val = 3 + p.val + q.val := by
    decide
  obtain ⟨p, q, hp, hq, heq⟩ := key ⟨n, by omega⟩ hn hlo
  exact ⟨p.val, q.val, hp, hq, heq⟩
