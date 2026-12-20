import OMAStatements.S_mo_143288

namespace OMA

theorem solution : type_of% @OMA.S_mo_143288.main := by
  intro V _ _ G _
  exact ⟨SimpleGraph.lapMatrix_posSemidef ℝ G, by
    ext v
    simp [SimpleGraph.lapMatrix, Matrix.mulVec, dotProduct]⟩

end OMA
