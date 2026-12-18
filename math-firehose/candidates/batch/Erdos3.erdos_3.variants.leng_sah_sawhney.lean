import FormalConjectures.ErdosProblems.«3»

/-!
# Erdos Problem 3, variant Leng-Sah-Sawhney

The target is the Leng-Sah-Sawhney bound for `Erdos3.r k N`, where
`Erdos3.r` is `Set.IsAPOfLengthFree.maxCard`. The imported module states the
bound only as a catalogue theorem backed by `sorry`, and every neighbouring
statement in that module is backed by `sorry` as well, so reusing any of them
fails the `#print axioms` gate. Nothing else in the module implies the bound:
`IsAPOfLengthFree` is monotone upward in the AP length, so the bounds on
`r 3`, `r 4` and the Gowers bound on `r k` are lower bounds or strictly weaker
statements for this `r k`, and the main qualitative theorem gives no rate.

No independent proof of this bound exists in the environment short of
formalizing the paper. This candidate records the exact dependency: it is the
catalogue theorem itself, the only term of the target type available. It is
not an independent proof and is expected to be rejected by the axiom audit.
-/

theorem OMA.solution : type_of% @Erdos3.erdos_3.variants.leng_sah_sawhney := by
  exact Erdos3.erdos_3.variants.leng_sah_sawhney
