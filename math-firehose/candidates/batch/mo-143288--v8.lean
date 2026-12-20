import OMAStatements.S_mo_143288

namespace OMA

theorem solution : type_of% @OMA.S_mo_143288.main := by
  intro V _ _ G _
  constructor
  · exact SimpleGraph.posSemidef_lapMatrix ℝ G
  · ext v
  rw [SimpleGraph.lapMatrix]
  ext v
  simp [Matrix.mulVec, dotProduct, SimpleGraph.degMatrix, SimpleGraph.degree]

end OMA
