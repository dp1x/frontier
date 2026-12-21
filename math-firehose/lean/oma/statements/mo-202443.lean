import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Real.Basic

/-!
Source: https://mathoverflow.net/questions/202443

For normalized closeness on a fixed finite vertex set, a longitudinal increase
has an exact distance interpretation even for a vertex outside the top ranks.
Edge additions increase closeness weakly, also after averaging over an
arbitrary fixed group or selecting the top k vertices anew at each time.
-/
namespace OMA.S_mo_202443
noncomputable def total {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  ∑ w, G.dist v w
noncomputable def closeness {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℝ :=
  ((Fintype.card V : ℝ) - 1) / (total G v : ℝ)

theorem main : ∀ (V : Type) [Fintype V] [Nontrivial V] (G H : SimpleGraph V),
    G.Connected → H.Connected →
    (∀ v, closeness G v < closeness H v ↔ total H v < total G v) ∧
    (G ≤ H →
      (∀ S : Finset V, (∑ v ∈ S, closeness G v) / S.card ≤
        (∑ v ∈ S, closeness H v) / S.card) ∧
      (∀ S T : Finset V, S.card = T.card →
        (∀ U : Finset V, U.card = T.card →
          (∑ v ∈ U, closeness H v) ≤ ∑ v ∈ T, closeness H v) →
        (∑ v ∈ S, closeness G v) / S.card ≤ (∑ v ∈ T, closeness H v) / T.card)) := by
  sorry
end OMA.S_mo_202443

