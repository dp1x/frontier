# cex-falsifiable - Phase 11 counterexample report

Agent: `cex-falsifiable` (Phase 11 counterexample specialist)
Date: 2026-12-20
Scratch dir: `R:\firehose\phase11\agents\cex-falsifiable\`
Repository: read-only; nothing in `C:\Users\Dhane\frontier` was modified.
No local Lean was run (Windows ARM64 - disabled). No web search was used.

Targets (Phase 10 shortlist, all finite-search claims):

| # | target | status | headline |
|---|--------|--------|----------|
| 1 | `OeisA247824.conjecture_2` | **blocked (partial)** | Witness `m = 2636932401176` independently confirmed to be a *valid* solution for `n = 1322164`, but its minimality (hence `a(n) = m`) is not independently verified. |
| 2 | `oeis-a401365` | **blocked** | `S_{-4}(n) < 0` verified by direct summation for all `n <= 7096762368` (max `S = -1`); the claimed Gallego counterexample is beyond that and cannot be located without the paper. |
| 3 | `oeis-a245595` | **audited** | `prime(20239789) = 378309887` divides `A006318(20239789)` - verified by exact modular arithmetic. The "first failure" part is not re-verified. |

All programs are Rust (no C/C++ compiler on this machine; `rustc` works) or Python 3.11, each bounded (seconds to ~2 minutes, low memory).

---

## 1. OeisA247824.conjecture_2

### Exact statement (pinned FC source)

Path: `FormalConjectures/OEIS/247824.lean` at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
(fetched with `curl.exe` into `fc-247824.lean`):

```lean
namespace OeisA247824
open Nat Set

/-- Least positive integer $m$ such that $m + n$ divides $\mathrm{prime}(m) + \mathrm{prime}(n)$.
If no such $m$ exists (or if $n = 0$), returns $0$. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else
  sInf { m : ℕ | 0 < m ∧ (m + n) ∣ (Nat.nth Nat.Prime (m - 1) + Nat.nth Nat.Prime (n - 1)) }

@[category research solved, AMS 11]
theorem conjecture_2 : ∀ n : ℕ, 2 < n → a n < n * (n - 1) := by
  sorry
end OeisA247824
```

Docstring: "Conjecture: $a(n) < n(n-1)$ for all $n > 2$. - Zhi-Wei Sun, Sep 25 2014.
Disproved by Khai-Hoan Nguyen-Dang (Oct 30 2026), who found the counterexample
$n = 1322164$, for which $a(1322164) = 2636932401176 > 1748116320732 = 1322164 \cdot 1322163$."

### What was done

Program `a247824_partial.rs` (sieve to `1e8`, odd-only bitset; `pi(1e8) = 5761455` reproduced):

- `a(1..5) = 1, 5, 5, 5, 2` - exactly the values of the FC test theorems `a_1..a_5`.
- `prime(1322164) = 20868473`.
- `1322164 * 1322163 = 1748116320732` and `2636932401176 > 1748116320732`: the inequality in the docstring is arithmetically true.
- No `m <= 5761455` is a solution for `n = 1322164` (so `a(1322164) > 5761455`).
- Range `3 <= n <= 50000`: no violation of `a(n) < n(n-1)` (69 n's inconclusive because `a(n)` was not found below the sieve bound; max found `a(n) = 4336472` at `n = 47744`).

**The witness value itself, independently checked** (`lucy.rs`, `a247824_prime_candidate.py`):

- `31*(m+n) - prime(n) = 81744924555067`, which is prime (deterministic Miller-Rabin).
- `m + n = 2636933723340` and `81744924555067 + 20868473 = 81744945423540 = 31 * 2636933723340`.
- Lucy prime counting (`lucy.rs`) gives `pi(81744924555067) = 2636932401176 = m` and
  `pi(81744924555066) = m - 1`, so **`prime(m) = 81744924555067`**.
- Therefore `(m+n) | prime(m) + prime(n)` exactly, quotient 31, i.e. `m` is a valid value for the defining set and `a(1322164) <= 2636932401176`.

The Lucy counter was validated against published values before use:
`pi(1e9)=50847534`, `pi(1e10)=455052511`, `pi(1e11)=4118054813`,
`pi(1e12)=37607912018`, `pi(1e13)=346065536839` (all reproduced exactly).

### What remains / exact blocker

Minimality: `a(1322164) = 2636932401176` additionally requires that **no** `m' < 2636932401176`
(and in particular none below `n(n-1) = 1748116320732`) is a solution. That means evaluating
`prime(m')` (or `pi`) across ~1.7e12 indices, i.e. prime counting up to ~5e13 over the whole range.
The upstream OMA reduction (cached in `R:\firehose\api-cache\wiki-frontier\OeisA247824.conjecture_2.json`)
does exactly this with block certificates at `pi(81744924555066)` scale; reproducing it independently is
far beyond a bounded (<= 5 min) program. So `a(1322164) = m` is **not** independently confirmed - only
`a(1322164) <= m`. If a future computation found a smaller valid `m' < n(n-1)`, the docstring's
disproof would be wrong; I can neither confirm nor exclude that.

Also note: even a verified `a(1322164) <= m` does **not** by itself disprove `a(n) < n(n-1)` - the
counterexample needs the lower bound.

### Convertible to `OMA.disproof`?

No, not plausibly. `OMA.disproof : ¬ (type_of% @OeisA247824.conjecture_2)` unfolds to
`∃ n, 2 < n ∧ n*(n-1) <= a n` and would have to prove `1748116320732 <= a 1322164`, i.e.
(a) every `m < 1748116320732` fails the divisibility (1.7e12 case checks whose `Nat.nth Nat.Prime`
arguments reach ~5e13), and (b) `Nat.nth Nat.Prime 2636932401175 = 81744924555067` (a certified
prime-counting theorem at 8e13). `norm_num` cannot evaluate `Nat.nth Nat.Prime` at such indices;
this would need a formalised Deleglise-Rivat-style prime counting certificate in Mathlib. Not
plausible with current tooling.

---

## 2. oeis-a401365

### Exact statement (OMA statement, pinned commit 9097e2f...)

`math-firehose/lean/oma/statements/oeis-a401365.lean` (module `OMA.S_oeis_a401365`):

```lean
namespace OMA.S_oeis_a401365
def chi (k : ℕ) : ℤ := if k % 4 = 1 then 1 else if k % 4 = 3 then -1 else 0
def lam (k : ℕ) : ℤ := (-1 : ℤ) ^ (Nat.primeFactorsList k).length
def a (n : ℕ) : ℤ := ∑ k ∈ Finset.Icc 1 n, lam k * chi k
def S (n : ℕ) : ℤ := ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - (Nat.primeFactorsList k).length) * chi k
theorem main : ∀ n : ℕ, 1 ≤ n → S n < 0 := by
  sorry
end OMA.S_oeis_a401365
```

The docstring says Sun's conjecture 1.3 asserts `S_{-4}(n) < 0` for all `n >= 1`, that
`S_{-4}(n) = -a(n)` because `chi_{-4}` vanishes on even `k`, and that "the OEIS comments say this
conjecture fails (Gallego 2026, Corollary 4), so the statement is expected to be false".

### What was done

- `a401365_search.rs` (segmented factorization sieve, tracks only `Omega` parity):
  direct summation of `S(n)` for all `n <= 4e9` (72 s run, twice with identical results).
  Result: **no n with S(n) >= 0; max S = -1, min S = -76169, S(4e9) = -65748**.
- `a401365_extend.rs` (u64 variant, wall-clock capped at 240 s): extended to
  **n = 7096762368** with **no failure**, `max S = -1`, `min S = -90079`, `S(7.1e9) = -21182`.
  The value `-1` is visited only 3 times in the whole range, the last at `n = 17` - so `S(n) <= -2`
  for all `17 < n <= 7.1e9`.
  `S` never reaches 0 in this range.
- `a401365_brute.py` (independent SPF-sieve implementation in Python): agrees exactly with the
  Rust program (e.g. `S(200000) = -222`, `S(1000000) = -1260`, no failure).
- The value `S(n) = -1` is only reached early: in `[1, 7.1e9]` there are 3 visits, the last at `n = 17`.

The sign convention is corroborated by the upstream solved step `oeis-a401365.R1.H1`
(`∀ n, 1 ≤ n → n ≤ 100000 → S n < 0`, solved) - my computation also finds `S n < 0` there.

### What remains / exact blocker

The claimed counterexample was not found up to n = 7096762368. The Gallego paper is not
available to me (no web access, nothing cached locally), so I cannot extract the explicit `n`.
The failure lies beyond the bounded range; reaching it by brute-force summation needs the actual
index. The walk's distance to 0 scales like `sqrt(n)` (`min S = -90079` at `7.1e9`, and `sqrt(7.1e9) = 84251`),
so a hitting time of order `1e10`-`1e12` is plausible. No witness can be persisted.

### Convertible to `OMA.disproof`?

No. `OMA.disproof` would be `¬∀ n, 1 ≤ n → S n < 0`, i.e. an explicit `n0` with `0 <= S n0`.
We do not have `n0` (no counterexample found up to `4e9`), and even given one, `S n0` is a `Finset`
sum over `n0` terms, each needing `Nat.primeFactorsList k`; kernel evaluation is `O(n0)` - for any
`n0 > 1e6` this is not plausible via `norm_num` (and `native_decide` is banned).

---

## 3. oeis-a245595

### Exact statement (OMA statement, pinned commit 9097e2f...)

`math-firehose/lean/oma/statements/oeis-a245595.lean` (module `OMA.S_oeis_a245595`):

```lean
namespace OMA.S_oeis_a245595
noncomputable def bell (m : ℕ) : ℕ := Fintype.card (Finpartition (Finset.univ : Finset (Fin m)))
/-- Part (ii) of Sun's conjecture (OEIS A245595): for `n > 2`, `prime(n)` does not divide the Bell
number `B(2n)`. -/
theorem main : ∀ n : ℕ, 2 < n → ¬ Nat.nth Nat.Prime (n - 1) ∣ bell (2 * n) := by
  sorry
end OMA.S_oeis_a245595
```

The docstring quotes OEIS A245595: "Conjecture (i) fails for the first time for n=20239789. In
particular, a(20239789)=0. - Max Alekseyev, Oct 05 2015", where (i) says `prime(n)` does not
divide the large Schroeder number `S(n)`. Note: the OMA `main` is part **(ii)** (Bell numbers);
part (i) is only in the docstring, and the problem-detail `statement` text describes part (i).
That mismatch in the upstream metadata is worth flagging.

### What was done (`a245595.rs`)

- Odd-only bitset sieve to `4.2e8`; `pi(1e8) = 5761455` check passed.
- `prime(20239789) = 378309887` (1-indexed, `prime(1)=2`); it is prime (trial division to
  `sqrt`), with `pi(p) = 20239789`.
- Large Schroeder numbers `S(k) = A006318(k)` satisfy `(k+1)S(k) = (6k-3)S(k-1) - (k-2)S(k-2)`.
  I computed them mod `p` with the division-free scaled recurrence
  `W(k) = (k+1)! S(k)`, `W(k) = (6k-3)W(k-1) - k(k-2)W(k-2)`, `S(k) = W(k) * ((k+1)!)^{-1} mod p`.
- Self-tests: `S(0..10)` equals `1,2,6,22,90,394,1806,8558,41586,206098,1037718` and matches the
  direct division recurrence; `S(10000) mod p = 298797709` matches an exact big-integer Python
  computation (`a245595_exact_check.py`).

### Computed values

`p = 378309887`:

| k | S(k) mod p |
|---|---|
| 20239786 | 17965803 |
| 20239787 | 128156802 |
| 20239788 | 227913897 |
| **20239789** | **0** |
| 20239790 | 46517542 |
| 20239791 | 81252099 |
| 20239792 | 53186825 |

The unique zero in `[n-3, n+3]` is at `k = n`, which confirms the convention `S(k) = A006318(k)`
(offset 0) and the divisibility claim: **`378309887 | A006318(20239789)`**.
(An earlier version of the program had an off-by-one in counting the prime 2 vs the number 1 in
the sieve; it reported `p = 378309863` and no divisibility. The bug was caught and fixed -
this is documented for honesty: the result depends on the exact prime index.)
No off-by-one remains: `pi(1e8)` and the primality/count checks are in the log.

### What remains / exact blocker

The word "first": that no `n < 20239789` fails. Checking all `n < N` costs `O(N^2)` modular
steps (~2e14 for N = 2e7), infeasible in a bounded run. The single-n divisibility is verified.

### Convertible to `OMA.disproof`?

Not applicable to the actual OMA `main` (Bell-number part (ii) - not refuted). If the Schroeder
part (i) were the statement, a disproof would need the explicit `n = 20239789` together with
`Nat.nth Nat.Prime 20239788 = 378309887` (a `pi(3.78e8)` computation - `norm_num` cannot do
`Nat.nth Nat.Prime`) and a 20-million-step modular recurrence for the Schroeder number in the
kernel. Not plausible via `norm_num`; a `native_decide` certificate would be the only practical
route and is banned.

---

## Files (all in `R:\firehose\phase11\agents\cex-falsifiable\`)

Search/computation programs:
- `a401365_search.rs` / `.exe` - segmented summation of `S(n)`, range to 4e9
- `a401365_extend.rs` / `.exe` - u64 variant with wall-clock cap (longer range)
- `a401365_brute.py` - independent Python SPF-sieve cross-check
- `a247824_partial.rs` / `.exe` - test values, range scan, witness arithmetic
- `a247824_prime_candidate.py` - Miller-Rabin of the witness prime
- `lehmer_pi.rs` - abandoned Lehmer attempt (superseded by Lucy; kept for the record)
- `lucy.rs` / `.exe` - Lucy prime counting (validated up to `pi(1e13)`), used to certify
  `pi(81744924555067) = 2636932401176`
- `a245595.rs` / `.exe` - prime sieve + Schroeder numbers mod p
- `a245595_exact_check.py` - exact big-integer Schroeder cross-check

Witnesses / results:
- `witness-oeis-a245595.json` - fully verified witness
- `witness-A247824.partial.json` - partial witness (divisibility verified, minimality not)
- `range-a401365.json` - negative range result (no counterexample found)

Logs:
- `a245595_run.log`, `a247824_partial_run.log`, `lucy_run.log`, `a401365_brute.log`,
  `a247824_prime_candidate.log`, `a401365_extend_run.log`, `a401365_search_run.log`

Source snapshots:
- `fc-247824.lean` (pinned formal-conjectures statement)
