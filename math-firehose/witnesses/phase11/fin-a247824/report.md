# fin-a247824 - Phase 11 finite-certificate report

**Target:** `OeisA247824.conjecture_2` (declaration `OeisA247824.conjecture_2`,
module `FormalConjectures.OEIS.«247824»`,
statement `theorem conjecture_2 : ¬ ∀ n : ℕ, 2 < n → a n < n * (n - 1)`).

**Status:** `blocked` (computation done, exact value not certified; Lean disproof infeasible).

## 1. Definition at the pin

Pinned source: `FormalConjectures/OEIS/247824.lean` @ `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
(local copy `247824.pinned.lean`, fetched from raw.githubusercontent.com).

```lean
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else
  sInf { m : ℕ | 0 < m ∧ (m + n) ∣ (Nat.nth Nat.Prime (m - 1) + Nat.nth Nat.Prime (n - 1)) }
```

So `a n` is the **least** positive `m` with `(m+n) | p_m + p_n`, where
`p_k = Nat.nth Nat.Prime (k-1)` is the k-th prime (1-indexed, `p_1 = 2`).

## 2. Computation

Tools: Rust (`rustc 1.99.0`) and CPython 3.11.5 on Windows ARM64. Scripts are in this
directory. Every number below was produced locally.

### 2.1 `p_n` (verified)

`p_1322164 = 20868473`. Verified by sieve (`scan.exe`) and independently by
`pi.exe 20868473 = 1322164` (prime counting, see 2.2). Matches the alleged data.

### 2.2 Exact prime counting (`pi.rs`, Lucy_Hedgehog/Meissel DP, O(n^(3/4)))

Validated against known values: pi(10^6)=78498, pi(10^8)=5761455,
pi(10^10)=455052511, pi(10^11)=4118054813, pi(10^12)=37607912018. Also the sieve
side was validated by the known 10^8-th prime 2038074743 = p_10^8 and
p_10^9 = 22801763489.

- `pi(81744924555067) = 2636932401176` (12 s). This equals the alleged
  `a(1322164) = 2636932401176`.
- `81744924555067` is prime (deterministic Miller-Rabin, bases 2..37; 64-bit).
  Hence `p_2636932401176 = 81744924555067`.
- `31 * (2636932401176 + 1322164) = 81744924555067 + 20868473`
  (`= 81744945423540`), i.e. `(m+n) | p_m + p_n`.

**Conclusion: `m* = 2636932401176` is genuinely in the defining set, so
`a(1322164) <= 2636932401176`. This only proves the alleged value is *a*
witness, not the least one.**

### 2.3 Exhaustive search for smaller m (`scan.rs`)

Segmented odd-only sieve; walks `m = 1,2,3,...` in order and tests
`(m + n) | p_m + p_n` directly (exactly the defining predicate):

- `m <= 10^8` (sieve to 2.1e9): **no hits**.
- `m <= 10^9` (sieve to 2.3e10): **no hits** (88 s).
- Cross-checked independently in Python for `m <= 5e6`: no hits.

So `a(1322164) > 10^9`.

### 2.4 Fixed-point structure and the k-brackets

Any solution `m` has an integer quotient `k = (p_m+p_n)/(m+n)` and is a fixed
point of `F_k(m) = max m (min B (pi'(k(m+n)-p_n)+1))`, `B = n(n-1)`
(for `m < B` one has `k <= 31`).
Converged values for k=16..20 reproduce the OMA thresholds exactly
(1868322, 5439831, 13035617, 30841311, 74817963), but their `t` values are
composite, so they are **not** solutions.

`brackets.py` checks every `m` in the OMA two-sided brackets
`[F_k^850(1), G_k^850(B-1)]` (from steps R2.H2/R2.H3 of the detail JSON) for
k = 16..30 with an interval sieve plus one exact `pi` per band: every
`pi'(t) = m-1` candidate in the brackets has composite `t`. **No exact hit in
any bracket.**

### 2.5 What is and is not established

| statement | status |
|---|---|
| `p_1322164 = 20868473` | verified |
| `2636932401176` is a valid witness (`m* in the defining set`) | verified |
| `a(1322164) > 10^9` | verified (exhaustive) |
| no solution in the OMA brackets k=16..30 | verified exactly (conditional on the bracket endpoints being right; k=16..20 endpoints reproduced independently) |
| no solution in the k=31 band below `n(n-1)` | **not verified** (needs ~850 exact pi evaluations at arguments up to 5.4e13) |
| `a(1322164) = 2636932401176` | **not established** |

**My value:** `a(1322164) ∈ (10^9, 2636932401176]`; exact value undetermined.
It does **not** differ from the alleged value on the evidence available (the
alleged value is a confirmed witness and no smaller solution was found in the
checked ranges), but the alleged equality is unproven. If a smaller solution
exists the counterexample collapses, since it would be `< n(n-1)`.

## 3. Lean `OMA.disproof` feasibility

**Verdict: infeasible (not merely hard). No candidate `.lean` is produced.**

- A disproof must establish `n(n-1) <= a n` for `n = 1322164`. Unfolding
  `a` (`sInf` over `{m | 0 < m ∧ (m+n) | ...}`) requires, at minimum, a proof
  that no `m < 1748116320732` satisfies the divisibility predicate - a `∀`
  over 1.75e12 values, each containing `Nat.nth Nat.Prime (m - 1)`, i.e. the
  (m-1)-th prime for `m` up to 1.75e12 (primes to ~5e13).
- `Nat.nth Nat.Prime j` is a linear search; the kernel can only evaluate it by
  walking every prime up to the j-th. Even the witness half needs
  `Nat.nth Nat.Prime 2636932401175 = 81744924555067` (kernel-unreachable), and
  the minimality half is 1.75e12 such evaluations.
- `decide`/`norm_num` cannot close this; `native_decide` is banned and would
  still need a verified prime-counting implementation plus the fixed-point
  argument (~850 exact pi evaluations per k value, arguments to 5.4e13).
- The OMA reduction tree in the detail JSON has 81 steps, most of them
  unsolved (including the witness steps R2.H1 and the k=31 minimality band);
  it would additionally require a formally verified prime-counting algorithm
  inside Lean.

`breaks_at`: kernel evaluation of `Nat.nth Nat.Prime` at indices up to
2.6e12, and `∀`-minimality over 1.75e12 candidates.

## 4. Files

- `247824.pinned.lean` - pinned target source.
- `pi.rs` / `pi.exe` - exact prime counting (validated); used for pi(8.17e13).
- `scan.rs` / `scan.exe` - exhaustive search for solutions m <= 1e9.
- `iterate.rs` / `iterate.exe` - fixed-point iteration / candidate enumeration.
- `brackets.py` - exact check of the OMA k-brackets.
- `fixpoint_small.py` - first small-scale exploration (sieve to 1e8).
- `steps.txt` - dump of the 81 OMA steps of the detail JSON.
