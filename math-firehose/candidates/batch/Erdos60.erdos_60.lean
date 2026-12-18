import FormalConjectures.ErdosProblems.«60»

/-!
# Erdős Problem 60

Every graph on `n` vertices with more than `ex(n, C4)` edges should contain
`≫ sqrt n` many copies of `C4`.

This is the Erdős–Simonovits conjecture, still open (erdosproblems.com/60):
He, Ma and Yang proved it for `n = q^2 + q + 1` with `q = 2^k`, and even two
copies of `C4` are not known to be forced in general.

This file is an unverified candidate.  It proves the unconditional steps the
Mathlib API provides:

* more than `ex(n, C4)` edges force a copy of `C4`
  (`SimpleGraph.IsContained.of_extremalNumber_lt_card_edgeFinset`);
* the number of copies of `C4` is at least `m - ex(n, C4)`
  (`SimpleGraph.le_card_edgeFinset_killCopies` and `SimpleGraph.free_killCopies`).

The final `sqrt n` bound is the open part; it is not closed here.
-/

open SimpleGraph Filter

/-- More than `ex(n, C4)` edges force `C4` to be contained in `G`. -/
lemma cycleGraph_four_isContained {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : extremalNumber n (cycleGraph 4) < G.edgeFinset.card) :
    IsContained (cycleGraph 4) G :=
  IsContained.of_extremalNumber_lt_card_edgeFinset (by simpa using h)

/-- `C4` is not the empty graph. -/
lemma cycleGraph_four_ne_bot : (cycleGraph 4 : SimpleGraph (Fin 4)) ≠ ⊥ := by
  intro hbot
  have hpre : (cycleGraph 4).Preconnected := cycleGraph_preconnected
  rw [hbot] at hpre
  have hreach : (⊥ : SimpleGraph (Fin 4)).Reachable 0 1 := hpre 0 1
  rw [SimpleGraph.reachable_bot] at hreach
  exact absurd hreach (by decide)

/-- The number of copies of `C4` in `G` is at least `m - ex(n, C4)`: deleting one
edge per copy leaves a `C4`-free graph.  This is the strongest bound the API gives,
and it is only one copy when `m = ex(n, C4) + 1`. -/
lemma card_sub_extremalNumber_le_copyCount {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.edgeFinset.card - extremalNumber n (cycleGraph 4) ≤ G.copyCount (cycleGraph 4) := by
  classical
  have h1 : G.edgeFinset.card - G.copyCount (cycleGraph 4) ≤
      (G.killCopies (cycleGraph 4)).edgeFinset.card :=
    le_card_edgeFinset_killCopies
  have h2 : (G.killCopies (cycleGraph 4)).edgeFinset.card ≤ extremalNumber n (cycleGraph 4) := by
    have hfree : (cycleGraph 4).Free (G.killCopies (cycleGraph 4)) :=
      free_killCopies cycleGraph_four_ne_bot
    have hle := card_edgeFinset_le_extremalNumber (G := G.killCopies (cycleGraph 4))
      (H := (cycleGraph 4 : SimpleGraph (Fin 4))) hfree
    have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
    exact hle.trans (le_of_eq (congrArg (fun k => extremalNumber k (cycleGraph 4)) hcard))
  omega

theorem OMA.solution : type_of% @Erdos60.erdos_60 := by
  classical
  refine ⟨1 / 2, by norm_num, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨4, ?_⟩
  intro n hn G hdec hG
  have hC4 : IsContained (cycleGraph 4) G := cycleGraph_four_isContained G hG
  have hK : G.edgeFinset.card - extremalNumber n (cycleGraph 4) ≤ G.copyCount (cycleGraph 4) :=
    card_sub_extremalNumber_le_copyCount G
  -- OPEN (Erdős Problem 60): the goal needs a `sqrt n` lower bound on the number of
  -- `C4` subgraphs.  `hC4` gives one copy, and `hK` gives `m - ex(n, C4)` copies,
  -- which is one when `m = ex(n, C4) + 1`; no known argument improves this to `sqrt n`.
