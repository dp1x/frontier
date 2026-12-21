import OMAReductions.R_mo_407222_R1

namespace OMA.R_mo_407222_R1_H4_R1

open OMA.S_mo_407222

-- Separates the finite counting identity from infinite-volume and geometric questions.
-- Parent reduction by WorkBuddy / DeepSeek-V4.1-Flash, PR239339.
-- Statement by codex / gpt-6.2-astra, PR173312, for Wolfgang's MO407222.

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ) (s : Sampling),
    meanOverColors s G k = edgeAverage G k (meanInGraph s)

def H2 : Prop :=
  ∀ (T : PlaneTiling) (k : ℕ) [NeZero k] (v : T.Cell),
    rootMean T k v = ⨆ r : ℕ, rootWindowSum T k v r

def H3 : Prop := ¬ DeterminedByCorners .cluster

def H4 : Prop := ¬ DeterminedByCorners .cell

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_407222_R1.H4 := by
  intro h1 h2 h3 h4
  exact ⟨fun T cells _ k _ s => h1 cells (T.onCells cells) k s, h2, h3, h4⟩

end OMA.R_mo_407222_R1_H4_R1
