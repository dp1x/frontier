# Algebra/number theory flagship scout

Read-only scout, 2026-12-21, for standalone portfolio repos `dp1x/<theorem-lean>`.
Pins used for every check:

- Mathlib **v4.33.1**, rev `0df444a360eaa60ab8c11dca51a86af692955474`
  (`math-firehose/lean/lake-manifest.json`) **[V local]**.
- google-deepmind/formal-conjectures, rev
  `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
  (`math-firehose/lean/README.md`, `PROVER-PLAYBOOK.md`) **[V local]**.

Evidence labels: **[V]** verified against a fetched source or a local file at the
pin; **[I]** inferred from the module tree at the pin (absence is *not* an exhaustive
declaration-level check); **[M]** from memory, **UNVERIFIED** in this session.

## Ranked shortlist

| Rank | Theorem | Area | Est. Lean lines | Main risk |
|---|---|---|---|---|
| 1 | Mason–Stothers theorem (polynomial abc) | commutative algebra | 400–700 | medium |
| 2 | Finite-field Kakeya theorem (Dvir) | finite field theory | 450–750 | medium |
| 3 | Wedderburn's little theorem | algebra / finite rings | 550–850 | medium–high (absence) |
| 4 | Kronecker's roots-of-unity theorem | number theory | 400–700 | medium |

The order is expected yield (tractability × absence confidence × prestige), not
prestige alone: Wedderburn is the most prestigious but its absence is the least
certain. All four are classics; see the coverage note on the 2015–2026 window.

---

## 1. Mason–Stothers theorem

| Field | Value |
|---|---|
| **Theorem** | Mason–Stothers theorem (polynomial abc), 1981/1984. |
| **Source** | R. C. Mason, *Diophantine Equations over Function Fields*, LMS Lecture Note Ser. 96, Cambridge Univ. Press (1984); independently W. W. Stothers, *Polynomial identities and Hauptmoduln*, Quart. J. Math. Oxford Ser. (2) 32 (1981) 325–342. Pre-arXiv, no arXiv id or DOI verified. Bibliographic details **[M]**. |
| **Exact statement sketch** | Let `K` be a field of characteristic 0, `a b c : K[X]` nonzero, pairwise coprime, `a + b = c`, with `c` nonconstant. Let `N₀(f)` be the number of distinct roots of `f` in an algebraic closure (equivalently `natDegree (radical f)` in char 0). Then `max (deg a) (deg b) (deg c) ≤ N₀(a*b*c) - 1`. Lean sketch: `theorem mason_stothers {K : Type*} [Field K] [CharZero K] (a b c : K[X]) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hsum : a + b = c) (hab : IsCoprime a b) (hbc : IsCoprime b c) (hac : IsCoprime a c) (hdeg : c.natDegree ≠ 0) : max a.natDegree (max b.natDegree c.natDegree) ≤ (a * b * c).radical.natDegree - 1`. Exact names/encoding **[M]**. |
| **Why tractable in Mathlib** | The pin already has `Mathlib/RingTheory/Polynomial/Radical.lean` and `Wronskian.lean` **[V module tree]**, plus derivative, `gcd`, `natDegree`, `IsCoprime`, `EuclideanDomain` and the char-0 lemma that a zero derivative forces a constant **[M names]**. Proof is one page: `W = a'b - ab' ≠ 0`; for each root `α` of `abc` of multiplicity `m`, `v_α(W) ≥ m - 1` (using `W = a'c - ac'` at roots of `c`), hence `abc / radical(abc) ∣ W`; `deg W ≤ deg a + deg b - 1`; conclude `deg c ≤ N₀ - 1`, and symmetrically for `a`, `b`. A nice extra: Fermat's Last Theorem for `K[X]` follows in ~100 lines. |
| **Estimated Lean lines** | 400–700: Wronskian setup and nonvanishing (80–120), multiplicity divisibility `abc/radical ∣ W` (180–320), degree bookkeeping and final inequality (80–120), optional FLT-for-`K[X]` corollary (80–120). |
| **Why portfolio-worthy** | A named gem with a short human proof, the function-field analogue of `abc`, and a headline corollary (FLT over polynomial rings). `dp1x/mason-stothers-lean` is a compact, self-contained flagship with real mathematical content. |

**Risks.** Absence was checked only at file level in `Mathlib/RingTheory/Polynomial`
(no Mason file) **[I]**; it could live under `Mathlib/FieldTheory/FunctionField` or
`Mathlib/NumberTheory`, so confirm with a Loogle/`#check` pass first. The main
formalisation cost is the multiplicity argument: `Polynomial.factorization` /
`rootMultiplicity` over a non-algebraically-closed base field and the transfer of
`p^{e-1} ∣ W` for each irreducible `p` need care. The exact API name of
`Polynomial.radical` is **[M]**.

---

## 2. Finite-field Kakeya theorem (Dvir)

| Field | Value |
|---|---|
| **Theorem** | Finite-field Kakeya theorem (Dvir, 2008). |
| **Source** | Z. Dvir, *On the size of Kakeya sets in finite fields*, **arXiv:0803.2336** (abstract fetched: the paper shows every finite-field Kakeya set has size at least `C_n * q^n`) **[V]**; J. Amer. Math. Soc. 22 (2009) 1093–1097; DOI `10.1090/S0894-0347-08-00607-3` appears in the fetched arXiv metadata **[V]**. |
| **Exact statement sketch** | For every `n ≥ 1` there is `C_n > 0` such that for every finite field `F` and every `K ⊆ F^n` that contains a line in every direction (`∀ a ≠ 0, ∃ x, ∀ t : F, x + t • a ∈ K`) one has `|K| ≥ C_n * |F|^n` **[V for this shape]**. The proof as I reconstruct it yields the exact bound `|K| ≥ Nat.choose (q + n - 1) n`: if `|K|` is smaller than the dimension of polynomials of total degree `≤ q - 1`, choose nonzero `P` of degree `≤ q - 1` vanishing on `K`; for each direction `t ↦ P(x + t a)` has `q` roots and degree `< q`, so its top coefficient `P_{deg P}(a)` vanishes for all `a`; a nonzero polynomial of degree `< q` cannot vanish everywhere on `F_q^n`. The exact binomial constant is **[M]** (my derivation), not verified against the paper text. |
| **Why tractable in Mathlib** | `MvPolynomial (Fin n) F` with `totalDegree`, `homogeneousComponent`, `eval` and `coeff` exists **[V module tree]**; `Mathlib/Algebra/MvPolynomial/SchwartzZippel.lean` is at the pin **[V]**, which supplies the final "degree `< q` and vanishes everywhere ⇒ zero" step. The existence of the vanishing nonzero `P` is finite-dimensional linear algebra (rank–nullity / evaluation map) **[M API]**. Finite fields are available via `ZMod`/`GaloisField`, and lines are plain `Finset` sums. No external theorem is needed. |
| **Estimated Lean lines** | 450–750: monomial basis and dimension of the degree-`≤ q-1` space (150–250), nonzero vanishing polynomial via linear algebra (100–150), line evaluation and top-part vanishing (120–200), final bound and packaging (60–100). |
| **Why portfolio-worthy** | Dvir's one-page proof settled the finite-field Kakeya conjecture and is a landmark of the polynomial method. `dp1x/finite-field-kakeya-lean` would be a famous, short, self-contained flagship with no analytic blockers. |

**Risks.** Dated **2008**, i.e. outside the strict 2015–2026 window; it is a modern
classic, not a textbook lemma, so drop it if the window is binding. The exact
binomial constant must be read off the paper. The dimension formula for the space
of polynomials of degree `≤ q - 1` is a small but real setup cost. Absence was
checked only in the `Mathlib/Combinatorics` tree (no Kakeya/cap-set file) **[I]**.

---

## 3. Wedderburn's little theorem

| Field | Value |
|---|---|
| **Theorem** | Wedderburn's little theorem (1905): every finite division ring is a field. |
| **Source** | J. H. M. Wedderburn, *A theorem on finite algebras*, Trans. Amer. Math. Soc. 6 (1905) 349–352 **[M]**; standard textbook proof, e.g. Jacobson, *Basic Algebra I*. No arXiv version. |
| **Exact statement sketch** | `theorem wedderburn (D : Type*) [DivisionRing D] [Fintype D] : ∀ x y : D, x * y = y * x` (or `CommRing D`). Let `Z` be the centre, `q = |Z|`, `n = finrank Z D`. If `n > 1`, the class equation of `Dˣ` is `q^n - 1 = (q - 1) + Σ (q^n - 1)/(q^d - 1)` over noncentral conjugacy classes, with `d ∣ n`, `d < n`. The cyclotomic polynomial `Φ_n(q)` divides `q^n - 1` and every quotient `(q^n - 1)/(q^d - 1)` (`d ∣ n`, `d < n`), but not `q - 1` (since `Φ_n(q) > 1` and `Φ_n(q) ≡ 1 mod q`). Contradiction. |
| **Why tractable in Mathlib** | The centre of a division ring is a field, `D` is a finite-dimensional `Z`-vector space and `|D| = q^n` via a basis; `Dˣ` is a finite group, so orbit–stabiliser gives the conjugacy-class sizes and the class equation can be assembled from `Fintype` cardinalities. The pin has a `Mathlib/RingTheory/Polynomial/Cyclotomic` directory **[V]**, including the divisibility `Φ_n ∣ X^n - 1` **[M API]**. No CFSG, PNT or other deep input: the proof is finite counting plus cyclotomic arithmetic. |
| **Estimated Lean lines** | 550–850: centre, finrank and cardinality `q^n` (150–250), conjugacy classes and class equation (150–250), cyclotomic divisibility and evaluation contradiction (200–300), final statement (50). |
| **Why portfolio-worthy** | A foundational named theorem with a beautiful counting proof, and a very visible "why is this true?" result. `dp1x/wedderburn-lean` is a serious algebra flagship. |

**Risks.** Absence is **[M]**: the `Mathlib/RingTheory` listing I fetched was
truncated before the letter W, so I could not check for a `Wedderburn` file. Given
the richness of the pin this is the largest single risk in the report; verify before
scoping. The class-equation API may need to be built, and the evaluation facts
`Φ_n(q) > q - 1` and `Φ_n(q) ≡ 1 mod q` need a small cyclotomic bookkeeping layer.

---

## 4. Kronecker's roots-of-unity theorem

| Field | Value |
|---|---|
| **Theorem** | Kronecker's theorem: a nonzero algebraic integer all of whose conjugates have modulus `≤ 1` is a root of unity. |
| **Source** | Classic (L. Kronecker, 19th century); no primary citation verified. Standard textbook theorem, e.g. in Niven, *Irrational Numbers*, Carus Math. Monographs 11 (MAA, 1956) **[M, citation UNVERIFIED]**. |
| **Exact statement sketch** | `theorem kronecker_root_of_unity {α : ℂ} (hint : IsIntegral ℤ α) (hne : α ≠ 0) (h : ∀ β : ℂ, (minpoly ℤ α).IsRoot β → ‖β‖ ≤ 1) : IsRootOfUnity α` (exact API names **[M]**). Mathematically: let `d = deg (minpoly ℤ α)`. For every `m`, `α^m` is an algebraic integer whose conjugates are among `{γ^m : γ conjugate to α}`, so all have modulus `≤ 1`; its minimal polynomial is monic of degree `≤ d` with integer coefficients bounded by `max_k (d choose k)`. Only finitely many such polynomials exist, so the set of all their roots is finite; `α^m` always lies in it. Pigeonhole gives `α^m = α^{m'}` with `m < m'`, hence `α^{m'-m} = 1`. |
| **Why tractable in Mathlib** | `Mathlib/RingTheory/Algebraic` exists at the pin **[V]**, with `minpoly`, `IsIntegral`, `Polynomial.roots`, `Polynomial.Splits` (ℂ is algebraically closed) and `IsRootOfUnity`/`IsOfFinOrder` **[M API]**. The coefficient bound is the elementary-symmetric-function estimate on bounded roots; the finiteness is `Set.Finite` of roots of a finite family of polynomials; the conclusion is a `Finset` pigeonhole. No deep theorem: the proof is exactly the kind of finiteness argument Mathlib is good at. |
| **Estimated Lean lines** | 400–700: minimal-polynomial and conjugate setup (100–150), coefficient bounds (100–150), finite family and pigeonhole (150–250), root-of-unity conclusion (50). |
| **Why portfolio-worthy** | A short, surprising theorem ("bounded conjugates force roots of unity") that makes a genuinely elegant standalone repo, `dp1x/kronecker-units-lean`, and adds a number-theory piece to the portfolio. |

**Risks.** Absence is **[M]** (not checked in `Mathlib/RingTheory/Algebraic` contents).
The source citation is the weakest of the four and should be replaced with a real
book/DOI before publishing. The coefficient-bound step needs Mathlib's
`Polynomial.coeff`/`roots` API for `Splits` polynomials; if the elementary-symmetric
lemma does not exist it is ~100 lines to add.

---

## Risks and notes

- **Absence is the dominant risk.** There is no local Mathlib checkout and no
  declaration-level search was possible; the 10-fetch budget was spent on module
  trees and two arXiv abstracts. Every "not in Mathlib" claim here is either a
  file-level check of one directory **[I]** or from memory **[M]**. Run a
  Loogle/`#check` pass at the pin before scoping any repo.
- **The pin is unusually rich.** Five of my initial candidates were excluded after
  checking: Erdős–Ginzburg–Ziv, Chebyshev extremal theorem, Combinatorial
  Nullstellensatz, Hadamard's inequality and Gershgorin's theorem are all present
  (see below). This is a reason to prefer recent/research-level theorems.
- **Date window.** Only Dvir (2008) is outside the strict 2015–2026 window; Mason
  (1981/84), Wedderburn (1905) and Kronecker (19th c.) are classic textbook
  material, which the brief also allows. I found no 2015–2026 algebra/number
  theory/analysis paper whose exact theorem I could both verify and scope within
  the fetch budget.
- **Reserves not scoped**, in decreasing order of interest (all absence **[M]**):
  Amitsur–Levitzki (1950, Proc. AMS 1, 449–463) — high prestige, but the proof
  architecture needs a one-day spike first; Karamata's inequality (analysis,
  majorisation/transfer proof); Markov brothers' inequality (approximation theory,
  proof harder); Lucas–Lehmer primality test (number theory, proof long);
  Frobenius's theorem on real division algebras.
- **Analysis lane.** Every analysis gem I probed is present at the pin or very
  likely present (Chebyshev extremal **[V]**, Euler sine product and cotangent
  partial fractions **[V module tree]**, Hadamard and Gershgorin **[V module
  tree]**). Karamata and Markov are the best remaining bets, but I did not have a
  fetch left to check them; no high-confidence analysis row is offered rather than
  inventing one.

## Verification log

**Checked [V] in this session**

- Local pins: `math-firehose/lean/lean-toolchain` (`v4.33.1`),
  `math-firehose/lean/lake-manifest.json` (Mathlib rev `0df444a3…`), and the
  formal-conjectures rev from `math-firehose/lean/README.md` and
  `PROVER-PLAYBOOK.md` (`9097e2f9…`).
- Mathlib module trees at the pin via the GitHub contents API:
  `Mathlib/Combinatorics` (no cap-set file; `Nullstellensatz.lean` present),
  `Mathlib/Combinatorics/Additive` (`ErdosGinzburgZiv.lean`,
  `CauchyDavenport.lean` present), `Mathlib/RingTheory/Polynomial` (no Mason file;
  `Radical.lean`, `Wronskian.lean`, `Chebyshev.lean` present),
  `Mathlib/Algebra/MvPolynomial` (no Combinatorial Nullstellensatz file;
  `SchwartzZippel.lean` present),
  `Mathlib/Analysis/SpecialFunctions/Trigonometric` and `.../Chebyshev`
  (`Extremal.lean` present), `Mathlib/RingTheory` (partial; truncated before W),
  `Mathlib/LinearAlgebra/Matrix` (partial; `Hadamard.lean`, `Gershgorin.lean`
  present, no Amitsur file in the visible A–P range).
- arXiv:1605.09223 abstract (Ellenberg–Gijswijt cap-set bound).
- arXiv:0803.2336 abstract and related DOI (Dvir finite-field Kakeya).
- Local formal-conjectures OMA statement cache: grep for `Mason`, `Stothers`,
  `Wedderburn`, `Amitsur`, `Levit`, `Staudt`, `Clausen`, `Wolstenholme`, `Kakeya`,
  `Ellenberg`, `Gijswijt` found no matching statement file (the Kakeya entries in
  the cache are the real Kakeya set conjecture, not finite-field Kakeya).

**Not checked (honest gaps)**

- No declaration-level search of Mathlib: no local checkout, no search engine, and
  the 10-fetch budget is exhausted.
- The full formal-conjectures tree at the pin: only the local OMA statement cache
  was grepped.
- File contents: `Combinatorics/Nullstellensatz.lean` (assumed to be Alon's
  Combinatorial Nullstellensatz), `LinearAlgebra/Matrix/Hadamard.lean`, the
  Chebyshev files. Their presence, not their exact declarations, is what was
  verified.
- Bibliographic details of all classic sources.

## Already present at the pin (excluded during the scan)

Erdős–Ginzburg–Ziv (`Combinatorics/Additive/ErdosGinzburgZiv.lean`) **[V]**,
Cauchy–Davenport (`Combinatorics/Additive/CauchyDavenport.lean`) **[V]**,
Combinatorial Nullstellensatz (`Combinatorics/Nullstellensatz.lean`) **[V path]**,
Chebyshev extremal theorem
(`Analysis/SpecialFunctions/Trigonometric/Chebyshev/Extremal.lean`) **[V]**,
Schwartz–Zippel (`Algebra/MvPolynomial/SchwartzZippel.lean`) **[V]**,
Hadamard's inequality (`LinearAlgebra/Matrix/Hadamard.lean`) **[V path]**,
Gershgorin (`LinearAlgebra/Matrix/Gershgorin.lean`) **[V]**.

## Coverage note

The Ellenberg–Gijswijt cap-set bound (2016) is already candidate #1 of
`flagship-scout-combinatorics-2026-12-21.md`; it is not duplicated here even though
it is the strongest recent finite-field target I know.
