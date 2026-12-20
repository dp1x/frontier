import OMAStatements.S_mo_143288

namespace OMA

theorem solution : type_of% @OMA.S_mo_143288.main := by
  intro V _ _ G _
  exact ⟨SimpleGraph.posSemidef_lapMatrix ℝ G, by
    simpa using SimpleGraph.lapMatrix_mulVec_one_eq_zero ℝ G⟩

end OMA
