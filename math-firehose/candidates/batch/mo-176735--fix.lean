import OMAStatements.S_mo_176735

namespace OMA

theorem solution : type_of% @OMA.S_mo_176735.main := by
  intro V _ _ G _
  exact ⟨SimpleGraph.isSymm_lapMatrix ℝ G, SimpleGraph.posSemidef_lapMatrix ℝ G⟩

end OMA
