import Solution.TrigClassic.Main

/-- Root-namespace wrapper matching the locked `Challenge.lean` declaration. -/
theorem classic_trig_inequalities :
    (∀ x ∈ Set.Ioo 0 (Real.pi / 2), Real.sin x / x < (2 + Real.cos x) / 3) ∧
    (∀ x ∈ Set.Ioo 0 (Real.pi / 2), (Real.cos x) ^ ((1 : ℝ) / 3) < Real.sin x / x) ∧
    (∀ x ∈ Set.Ioo 0 (Real.pi / 2), 2 < (Real.sin x / x) ^ 2 + Real.tan x / x) ∧
    (∀ x ∈ Set.Ioo 0 (Real.pi / 2), 3 < 2 * (Real.sin x / x) + Real.tan x / x) ∧
    (∀ x ∈ Set.Ioo 0 Real.pi,
      (Real.pi ^ 2 - x ^ 2) / (Real.pi ^ 2 + x ^ 2) ≤ Real.sin x / x) := by
  exact TrigClassic.classic_trig_inequalities_aux
