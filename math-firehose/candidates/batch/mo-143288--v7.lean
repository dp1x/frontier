import OMAStatements.S_mo_143288

namespace OMA

theorem solution : type_of% @OMA.S_mo_143288.main := by
  intro V _ _ G _
  constructor
  · exact SimpleGraph.posSemidef_lapMatrix ℝ G
  · ext v
  simp [SimpleGraph.lapMatrix, Matrix.mulVec, dotProduct, SimpleGraph.degMatrix, SimpleGraph.degree_eq_card_neighbors]

end OMA
