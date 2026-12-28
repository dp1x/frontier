import Solution.Alzer.Helpers

open scoped BigOperators

namespace Alzer

lemma K_compact {n : ℕ} (x : Fin n → ℝ) : IsCompact (K x) := by
  let B : Set (Fin n → ℝ) :=
    Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) (1 / 2))
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hsum_closed : IsClosed {z : Fin n → ℝ | ∑ i, z i = ∑ i, x i} := by
    refine isClosed_eq ?_ continuous_const
    exact continuous_finset_sum' Finset.univ (fun i _ => continuous_apply i)
  have hKeq : K x = B ∩ {z : Fin n → ℝ | ∑ i, z i = ∑ i, x i} := by
    ext z
    constructor
    · intro hz
      refine ⟨?_, hz.2⟩
      rw [Set.mem_pi]
      intro i _
      exact hz.1 i
    · intro hz
      refine ⟨?_, hz.2⟩
      intro i
      have hi := hz.1
      rw [Set.mem_pi] at hi
      exact hi i (Set.mem_univ i)
  rw [hKeq]
  exact hB.inter_right hsum_closed

lemma exists_minimizer {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 < x i ∧ x i ≤ 1 / 2) :
    ∃ z ∈ K x, IsMinOn F (K x) z := by
  have hKne : (K x).Nonempty :=
    ⟨x, ⟨fun i => ⟨le_of_lt (hx i).1, (hx i).2⟩, rfl⟩⟩
  have hcont : ContinuousOn F (K x) := (continuous_F n).continuousOn
  exact (K_compact x).exists_isMinOn hKne hcont

end Alzer
