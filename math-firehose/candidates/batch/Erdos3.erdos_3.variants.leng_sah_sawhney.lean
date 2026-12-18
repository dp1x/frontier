import FormalConjectures.ErdosProblems.«3»

/- Round 2 for Erdos3.erdos_3.variants.leng_sah_sawhney.

Round 1 submitted the catalogue theorem itself. The salvo rules exclude reuse
of a sorry-backed declaration, so that candidate is withdrawn and nothing from
the catalogue is used here.

What remains is the open mathematical core: the Leng-Sah-Sawhney bound for
`Erdos3.r k N` with k >= 5, i.e. an explicit Szemeredi-type upper bound on the
largest k-AP-free subset of {1, ..., N}. Nothing in this environment provides
it. Mathlib's additive combinatorics covers only 3-term APs (ThreeAPFree,
rothNumberNat, rothNumberNat_isLittleO_id, Behrend lower bounds); those give no
rate, and for k >= 5 a k-AP-free set need not be 3-AP-free, so they do not
bound `r k` from above. Every other statement in the imported module is
sorry-backed and may not be reused.

No proof exists here short of formalizing the paper, so the file stops at the
open core instead of faking it. -/

theorem OMA.solution : type_of% @Erdos3.erdos_3.variants.leng_sah_sawhney := by
  intro k hk
  -- OPEN CORE: the Leng-Sah-Sawhney bound itself. No rate for `r k N` is
  -- available without the deep theorem, and the catalogue theorem is
  -- sorry-backed so it may not be reused.
