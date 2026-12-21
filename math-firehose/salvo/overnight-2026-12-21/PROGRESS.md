# Phase 15 overnight harvest - progress log

Started: 2026-12-21T02:46:48+04:00 (local, UTC+4).
Host: Windows 11 ARM64, 12 GB RAM, R: 4 GB ramdisk.
Start state: free RAM 6.42 GB, C: free 75.89 GB, R: free 3.91 GB.
`dp1x/frontier` visibility: **PUBLIC** (full 12-shard CI matrix free tonight).
Upstream head at start: `c05a7eef` on `lefttosolve2/open-math-agents` main.

## Wave 0 - initialization, live PR status, feed refresh, 9-lead audit

- `R:\firehose\pids.json` initialized to `[]` (no child processes spawned yet).
- Live PRs: **#327658** OPEN (PartitionParity.subbarao.odd.R2.H1.R1),
  **#327660** OPEN (PerfectNumbers.odd_perfect_number.lower_bound.R2.H2.R1).
  Neither merged -> no Euler-theorem queue addition.
- Feed refresh (trees API, path+blob-sha diff of `statements/` and `reductions/`
  between `0afeb4bb` and `c05a7ee`): **29 new statements, 152 new reductions,
  0 modified, 0 removed** in ~2h45m.
- 9 Phase 14 disproof leads: **all 9 dropped** - 8 have open proof PRs upstream
  and `mo-393579` is solved upstream. Priority A from Phase 14 leads is EMPTY.

### 9-lead audit (live status + literal-statement verdict)

| id | live-clean? | math verdict | note |
|---|---|---|---|
| mo-235288 | NO - proof PR #261731 | genuine: `d=1, r_n=n` makes `ratio` diverge (exact measure formula checked n=1,2); no `C` can satisfy the ∀d conjunct | Lean disproof needs heavy measure theory |
| mo-316622 | NO - proof PRs #326152/#326153 | genuine: `A=ℂ[x]`, `V=⊤` => every `U` is ℂ minus a finite set; π₁ is a countable free group but the absolute Galois group of ℂ(x) is uncountable | needs π₁ computation (not in Mathlib) |
| mo-380325 | NO - proof PR #326374 | likely genuine: `L=ℤi+ℤ`, `k=2`, ringClassField = ℚ(i), but G₄ = Γ(1/4)⁸/(960π²) is transcendental | depends on deep transcendence result |
| mo-393579 | NO - **solved upstream** + PRs #315176/#280606 | genuine for A=3: with S={2}, a=1, y=x the error ~ x/log²x eventually exceeds εx/log³x for every X | needs PNT (not in Mathlib) |
| mo-397131 | NO - proof PRs #325321/#307762 | genuine: under choice `(Mat_1)` gives an infinite strictly descending sequence of cardinals, contradicting well-foundedness | formalizable (medium) |
| mo-401135 | NO - proof PR #314063 | **witness flawed**: germ₀(g∘h) = germ_{h(0)}(g) ∘ germ₀(h) and h(0)≠0 in general, so the claimed invariant is not multiplicative; no valid disproof established | discard until repaired |
| mo-412559 | NO - proof PR #323193 | genuine: CollarEquivalent forces S=R (modulus) and F=rotation; a twisted inner collar is not linear on any band | needs annulus automorphism theorem |
| mo-451125 | NO - 7 proof PRs (#317467 ... #317594) | genuine for g=I: projectivity forces multiplicative c with c²=1/(z₁z₂); a multiplicative Laurent map is a monomial, impossible, and conjugation forces equal exponents | formalization very heavy |
| mo-495439 | NO - proof PRs #321728/#321725 | genuine for n=2: skew + `(T w u)v=(T w v)u` forces T=0 (alternating trilinear form on ℝ² vanishes), while the constant-curvature R is nonzero and satisfies the hypotheses | formalizable (medium) |

Wave 0 verdict: 0 live-clean leads; 0 PRs opened; no PIDs spawned.

## Wave 1 (in progress)

- Overnight driver math-firehose/overnight.py + RUNBOOK.md written and unit-validated: health gate, PID ledger (add/reap with start-time+PID-reuse refusal), 5-gate auto-PR logic (good candidate passes; H-loophole and missing-CI rejected), wave lock.
- Pool funnel: 1871 unsolved fresh statements; live-checked ~70, locked 16 clean targets; ~14% clean rate (~86% contested/solved).
- Tractable from locked set: mo-92966 (lattice transversals), mo-331545 (quadratic scheme step); prover subagents dispatched. All other locked targets triaged research-level and parked.
- CI round 1 on firehose/ci-runner: run 50694440031 (sha 102342ef) - mo-92966 failed (rewrite pattern, unknown Finset.card_insert_of_not_mem); round 2 dispatched.
- Reductions triaged: new tiny reductions pair trivial H1 with open-problem H2 (steps pay only when the tree closes) -> excluded from the unattended lane.
- R: usage ~120 MiB + CI worktree; 0 broad kills; pids.json all clean so far.

### Wave 1 update (dedup hardening)

- Discovered the API solved flag lags upstream merges: mo-92966 and mo-331545 both already have merged proofs on main (live check had called them clean). New ground truth: proofs-index of upstream main (77,661 files) checked OFFLINE before any live check or proof effort; gate now fails closed on it.
- mo-331545 CI round 3: GREEN (OMA guard ok, axioms exactly propext/Classical.choice/Quot.sound) - independent proof of an already-solved target, archived to candidates/superseded_upstream (no PR).
- mo-92966: round 1-2 red (rewrite pattern + unknown lemma, then targeted fixes), then found already solved upstream; round-2 work archived.
- 24 live-clean targets locked this wave; triage subagent classifying them.

## Wave 2 (post-dedup funnel)

- Lock with proofs-index filter: 30 checked, 6 live-clean and genuinely unsolved (mo-463904 statement fetch pending; mo-416864, mo-425709, mo-440895, mo-454107, mo-50672) - all triaged DEEP (Szpiro density, orbifold convex realization, bi-Lipschitz smooth patch, Cohn-Elkies auxiliary, quasi-fixed-point rationality); no prover dispatched.
- Known-results lane probed: target format is import FormalConjectures.ErdosProblems.<n> + theorem OMA.solution : type_of% @<FC decl>. Of 600 easiest known results only 36 are unsolved+unclaimed+no-merged-proof; sampled ones need Bruck-Ryser/computer search (Erdos723 leq_11) or Balogh-Clemen-Lidicky + McKay catalogue (Erdos23 n5). Deep formalizations.
- Wave 1 tally: 5 prover dispatches, 3 CI rounds, 2 CI-green independent proofs (mo-331545 r3, mo-259540 r4) - both already solved upstream, archived to candidates/superseded_upstream/, 0 PRs opened. mo-92966/mo-202443 also pre-solved upstream.
- Automation 'firehose overnight wave' (aut_295cc11a20013aynHPk9RJzntX) armed: every 40 min, expires 12:20 local; first run 04:11 correctly skipped on the wave lock.
- pids.json: 2 test processes (1 reaped, 1 refused-on-PID-reuse), 0 broad kills. R: usage ~125 MiB + CI worktree.

## Wave 3 (8-target lock, all deep - 0 candidates)

- Wave lock 3 acquired; health ok (RAM 5.87 GB free, R: 124.6 MiB used); wave-2 scratch absent; pids reap --wave 2 = 0.
- `lock --n 8 --wave 3`: 84 checked, 8 live-clean locked:
  independent-transversals-count-at-twice-maximum-degree, mo-500179,
  sharp-counting-progression-free-subsets, mo-427362, mo-507588, mo-449367,
  mo-216075, square-free-words-from-three-letter-lists.
- Triage (all 8 statements read; 6 vendored, 2 read from cached API payloads):
  every target is research-level - open conjectures (Buys-Kang-Ozeki independent
  transversals, Cameron-Erdos counting, Rosenfeld list conjecture) or deep
  analysis/geometry (s-harmonic analyticity, 4-manifold fundamental groups,
  Hurwitz isometry bound, complete Kahler metrics) plus the Warner ULC gluing
  theorem (closed-cofibration/HEP machinery). 0 proof/disproof candidates;
  no CI round (ci_runner refuses an empty batch by design); no PRs.
- Cheap sanity check of the square-free lists conjecture (single-threaded Python,
  n=4,5, alpha<=5): minimum listCount equals ternaryCount at identical lists -
  no counterexample found.
- pids reap --wave 3: nothing spawned this wave; 0 broad kills.

| 4 | 112 checked, 8 locked (all research-level) | 0 | 0 | 0 | - |

## Wave 5 (8-target lock, all deep - 0 candidates)

- Wave lock 5 acquired; health ok (RAM 5.81 GB free, R: 125.5 MiB used);
  pids reap --wave 4 = 0 tracked PIDs; R:\firehose\wave-4 scratch deleted.
- `lock --n 8 --wave 5`: 63 checked, 8 live-clean locked: mo-438252,
  mse-380643, mo-500633, mo-447793, mo-410120, mo-382189, mo-275204,
  mo-488967.
- Triage (all 8 statements read; mo-410120 not vendored - read from the cached
  API payload): every target is research-level. mo-438252 builds a compact
  simply connected CY threefold with b2=0, b3=2; mse-380643 IS P != NP;
  mo-500633 needs Jordan-Brouwer + collar/isotopy theory; mo-447793 is
  Harrison's omega_1^CK*(1+eta) theorem; mo-410120 is an OPEN Banach-space
  question (Dedekind finiteness of B(X), B(X)**); mo-382189 needs Hausdorff
  dimension machinery for the diagonal flow; mo-275204 is Pardon's
  critical-point bound; mo-488967 needs WEP/QWEP for full group C*-algebras.
  0 proof/disproof candidates; no CI round (ci_runner refuses an empty batch);
  no PRs; no PIDs spawned.

| 5 | 63 checked, 8 locked (all research-level) | 0 | 0 | 0 | - |

| 6 | 63 checked, 8 locked (all research-level) | 0 | 0 | 0 | - |

| 7 | 42 checked, 8 locked (all research-level) | 0 | 0 | 0 | - |

| 8 | 70 checked, 8 locked (all research-level) | 0 | 0 | 0 | - |

## Wave 9 (8-target lock, all deep - 0 candidates)

- Wave lock 9 acquired; health ok (RAM 5.88 GB free, R: 126.2 MiB used);
  pids reap --wave 8 = 0 tracked PIDs; R:\firehose\wave-8 scratch deleted.
- `lock --n 8 --wave 9`: 66 checked, 8 live-clean locked: mo-511764, mo-369910,
  mo-471120, mo-223636, mo-483808, mo-296246, mo-382812, mo-439448.
- Triage (all 8 statements read; 5 vendored, 3 read from cached API payloads):
  every target is research-level. mo-511764 is weighted Riesz measure growth
  for complete conformal metrics with nonnegative Ricci (deep PDE/analysis);
  mo-369910 asks whether all lens spaces are bounded-component integer surgery
  from S^3 (3-manifold topology); mo-471120 asks for isospectrally equivalent
  exotic spheres (open, spectral geometry); mo-223636 is exact-degree Dehn
  function realizability (open, geometric group theory); mo-483808 needs a
  harmonic representative of the identity homotopic to id from a closed
  hyperbolic manifold (Eells-Sampson, heavy Riemannian geometry); mo-296246 is
  the Haagerup-Kraus AP for Thompson's group V (open, operator algebras);
  mo-382812 is a volume bound for hyperbolic n-manifolds covered by m round
  balls (open geometry); mo-439448 is bounded genus for compact orientable
  leaves of a codimension-one foliation (3-manifold topology + singular
  homology ranks). 0 proof/disproof candidates; no CI round (ci_runner refuses
  an empty batch); no PRs; no PIDs spawned.

| 9 | 66 checked, 8 locked (all research-level) | 0 | 0 | 0 | - |

## Wave 10 (8-target lock, all deep - 0 candidates)

- Wave lock 10 acquired; health ok (RAM 5.92 GB free, R: 126.4 MiB used);
  pids reap --wave 9 = 0 tracked PIDs; R:\firehose\wave-9 scratch deleted.
- `lock --n 8 --wave 10`: 61 checked, 8 live-clean locked: mo-488270,
  mo-497847, mo-354170, mo-404691, mo-133389, mo-233020, mo-58500, mo-363419.
- Triage (all 8 statements read, all vendored): every target is research-level.
  mo-488270 is reciprocal-conformal-factor scalar curvature on spherical
  developing maps (Riemannian geometry/PDE); mo-497847 asks for a nontrivial
  homomorphism between identity-component diffeomorphism groups of spheres of
  different dimensions (a suspension-style construction exists mathematically,
  but formalizing it against the smooth-isotopy definitions is huge);
  mo-354170 is the sharp Weyl law for approximation numbers of multiplication
  by sqrt(V) (Sobolev/spectral theory); mo-404691 is a uniform prime-factor
  bound for link surgery in S^3 (3-manifold topology; `Surgery 0 M` is
  trivially true as formalized, but turning that gap into a Lean disproof needs
  a nontrivial prime 3-manifold, i.e. heavy topology); mo-133389 is
  Gromov-Hausdorff vs Lipschitz convergence with a Ricci lower bound (metric
  geometry); mo-233020 is Diophantine approximation by periodic points in
  Julia sets (measure of maximal entropy machinery); mo-58500 is the
  Engel-de Gaay Fortman-Schreieder negative resolution for abelian varieties
  vs Jacobians of curves (deep algebraic geometry); mo-363419 is
  just-infiniteness of branch groups of intermediate growth (open-ended group
  theory). 0 proof/disproof candidates; no CI round (ci_runner refuses an empty
  batch); no PRs; no PIDs spawned.

| 10 | 61 checked, 8 locked (all research-level) | 0 | 0 | 0 | - |

## Wave 11 (8-target lock, all deep - 0 candidates)

- Wave lock 11 acquired; health ok (RAM 5.9 GB free, R: 126.6 MiB used);
  pids reap --wave 10 = 0 tracked PIDs; R:\firehose\wave-10 scratch deleted.
- `lock --n 8 --wave 11`: 90 checked, 8 live-clean locked: mo-212452,
  mo-353195, mo-119332, mo-106971, mo-322532, mo-143331, mo-433914, mo-335980.
- Triage (all 8 statements read; 7 vendored, mo-322532 read from the cached
  API payload): every target is research-level. mo-212452 is Gromov
  compactness for manifolds with boundary under Ricci and second fundamental
  form bounds (geometric analysis); mo-353195 is the polytopality conjecture
  for order complexes of open Bruhat intervals (open conjecture); mo-119332 is
  the isometric extension of a strictly convex simple disk to a Zoll sphere
  (Riemannian geometry/PDE); mo-106971 computes the homotopy type of
  TOP(4)/PL(4) through a simplicial realization (algebraic topology, proves it
  is not K(Z/2,3)); mo-322532 is an open question on completeness of compact
  semi-Riemannian constant-curvature manifolds; mo-143331 asserts exactly
  68,897,913,659 forbidden minors for wye-delta-wye reducibility (exhaustive
  classification of a paper); mo-433914 is uniqueness up to isometry and
  scaling of the maximum-symmetry metric on irreducible compact symmetric
  spaces (deep Lie theory/Riemannian geometry); mo-335980 constructs a
  compact non-Kahler manifold with unique complex and symplectic structures
  (hard existence construction). 0 proof/disproof candidates; no CI round
  (ci_runner refuses an empty batch); no PRs; no PIDs spawned.

| 11 | 90 checked, 8 locked (all research-level) | 0 | 0 | 0 | - |

| 12 | 110 checked, 8 locked (all research-level) | 0 | 0 | 0 | - |

## Wave 13 (8-target lock, all deep - 0 candidates)

- Wave lock 13 acquired; health ok (RAM 5.92 GB free, R: 127.0 MiB used);
  pids reap --wave 12 = 0 tracked PIDs; no R:\firehose\wave-12 scratch.
- `lock --n 8 --wave 13`: 215 checked, 8 live-clean locked: mo-243624,
  mo-408721, mo-478910, mo-376529, mo-397111, mo-314701, mo-17959, mo-325764.
- Triage (all 8 statements read, all vendored): every target is research-level.
  mo-243624 is the open Pál-Vértesi limit conjecture for the I3322 Tsirelson
  bound; mo-408721 needs minimal-surface existence theory for the S^3/RP^3
  conclusion; mo-478910 needs isotopy extension and disk-embedding theory over
  singular homology; mo-376529 is compactness of embedded minimal tori in
  S^2 x S^1; mo-397111 is Fujiki class C deformation stability
  (Tian-Todorov); mo-314701 is a curvature/diameter/volume existence problem;
  mo-17959 needs a full linear-time RAM algorithm with a correctness proof;
  mo-325764 bundles dim-2 topological CST, the binary icosahedral
  double-suspension counterexample and a subquotient criterion. 0 proof/disproof
  candidates; no CI round (empty batch); no PRs; no PIDs spawned.

| 13 | 215 checked, 8 locked (all research-level) | 0 | 0 | 0 | - |

## === PHASE 15 OVERNIGHT CLOSED-LOOP REPORT (10H) ===

Window: 2026-12-21T02:46:48+04:00 -> 2026-12-21T12:12+04:00 (9h26m elapsed;
final wrap-up triggered by the 9h15m stop threshold). Branch `feat/math-firehose`.
`AUTOPR-HALT`: absent. No wave lock held at close.

**Upstream PR status (live at close):**
- #327658 `PartitionParity.subbarao.odd.R2.H1.R1` - OPEN
- #327660 `PerfectNumbers.odd_perfect_number.lower_bound.R2.H2.R1` - OPEN
- Firehose PRs opened tonight: **0** (cap 25 unused); `OPENED-PRS.md` lists none.

**What the night produced:** waves 0-13 (14 waves). All CI activity was in
waves 1-2 (4 rounds); from wave 3 on every locked target was research-level
(open conjectures, deep geometry/analysis/topology/operator algebras) and no
candidate was written. Two CI-green independent proofs (mo-331545 round 3,
mo-259540 round 4) were archived to `candidates/superseded_upstream/` because
the targets were already solved upstream - deliberately no PR. Key dedup
finding: the upstream `/api/solved` flag lags merges, so the proofs file index
of upstream main is now the gate's ground truth (fails closed). No verified new
finding tonight; the bottleneck is upstream difficulty, not CI.

**Cleanup at close:** PID ledger has 0 live entries (test PIDs closed; one
refused on PID reuse, never force-killed; no broad kills). `R:\firehose\wave-*`
and `R:\firehose\src` purged; 226.5 MiB remains (api-cache 109 MiB, wt 18 MiB),
well under the 512 MiB cap. Health at close: RAM free 5.9 GB, R: free 3.78 GB.

## Phase 16 Wave 1 (direct in-session, 2026-12-21 ~16:05-16:42 local)

- Automation aut_295cc11a is done/expired (no active timer); no stale wave lock (R:\firehose\WAVE.lock absent). Execution owned by this session.
- Live status: #327658 PartitionParity.subbarao.odd.R2.H1.R1 OPEN; #327660 PerfectNumbers.odd_perfect_number.lower_bound.R2.H2.R1 OPEN (updated_at 12-20 13:08Z, no reviews). Neither merged.
- Fresh 0-2h feed: 13 new statements; 9 already have merged proofs; 4 absent from proofs index, all live-contested or statement-only encodings. Stale-pool elementary statements: 18/18 already have 3-5 open proof PRs (the 85% contention holds).
- New feed tooling: math-firehose/feed_refresh.py (path+blob-sha diff of statements/ and reductions/ via trees API with 429 backoff, state under R:\firehose\api-cache\feed\).
- Salvage: two CI-verified reductions never submitted - Green14.W_3_20.R2.H2.R1 and CarmichaelTotient.carchimaelTotient_bound.R1.H1.R1 - parent files byte-identical to upstream main, both live-clean (0 conflicting PRs), lint 0.
- CI round 1 on firehose/ci-runner (run https://github.com/dp1x/frontier/actions/runs/50800670178): both PASS (OMA guard ok).
- 5-gate: green for both (reduction-aware gate: step nodes 404 on /api/problems by design; offline proofs/ + reductions/ indexes are ground truth). Added reductions/ packaging to open_pr and reduction checks to gate_semantics.
- AUTO-PRs OPENED: #331726 (CarmichaelTotient.carchimaelTotient_bound.R1.H1.R1), #331729 (Green14.W_3_20.R2.H2.R1) - each a single reductions/<id>.lean file on a fork branch from dp1x main, sha256-verified byte-identical.
- PIDs: only harness background shells (CI runner sh_29892e4..., clone sh_2989969...); no broad kills. R: usage ~127 MiB.

## Phase 16 Wave 2 (direct in-session)

- CI round 2 (Green14.W_3_19.R3.H2.R1): batch-verify ran 47+ min re-elaborating the 502 KB parent Green14.W_3_19.R3.lean; cancelled, moved to candidates/slow-batch for a dedicated round.
- CI round 3: LovaszConjecture.lovasz_conjecture.variants.dense.R1.H1.R1 and wp-ryser-s-conjecture.R2.H2.R1 both FAIL on a Lean parse error (doc comment /-- -/ before namespace; parser expects a declaration). Fixed to -- line comments.
- CI round 4 (run https://github.com/dp1x/frontier/actions/runs/50806255521): both PASS (OMA guard ok, axioms propext/Classical.choice/Quot.sound).
- AUTO-PR #331869 opened: LovaszConjecture.lovasz_conjecture.variants.dense.R1.H1.R1 (splits CHM at Dirac threshold 1/2).
- wp-ryser-s-conjecture.R2.H2.R1 BLOCKED at gate 1: upstream merged reductions/wp-ryser-s-conjecture.R2.H2.R1.lean during our CI round (r=2/Konig split); archived to candidates/superseded_upstream. This is the gate working, not a failure.
- Fresh feed refresh (1h window): 34 new statements, 42 new reductions; 30 of 34 statements absent from the proofs index; live-checked all 30: 1 clean (mo-280940, descriptive set theory, research level), 29 contested -> 3% clean rate on brand-new statements (swarm claims within ~1h).
- Pool sweep: next 24 shortest unsolved statements live-checked: 2 clean (mo-499165, factorial-separation-from-perfect-powers - both research level), 22 contested -> 8% clean rate.
- Disk cleanup: deleted the failed blobless upstream clone (2.57 GB, checkout filled R:) and stale CI artifact temp dirs; R:\firehose now ~71 MB, R: free ~3.9 GB.

## Phase 16 close

- Durable report: math-firehose/salvo/overnight-2026-12-21/PHASE16-REPORT.md.
- PRs this session: #331726 (upstream CI pass), #331729 (upstream CI pass), #331869 (upstream CI pending). None merged yet.
- Health at close: RAM free 2.17 GB, R: free 3.81 GB, R:\firehose 71.3 MiB, PID ledger 0 running, 0 broad kills.
