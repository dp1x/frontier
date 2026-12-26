import Solution.CartanDieudonne.Decomp

/-!
# One-dimensional case of Cartan–Dieudonné
-/

namespace CartanDieudonne

open LinearMap

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- In dimension one, an isometry is either the identity or a single reflection. -/
theorem cartan_dieudonne_dim_one [FiniteDimensional K V] [NeZero (2 : K)]
    {B : LinearMap.BilinForm K V} (hSymm : B.IsSymm) (hND : B.Nondegenerate)
    (hfin : Module.finrank K V = 1) (g : V ≃ₗ[K] V) (hIso : ∀ x y : V, B (g x) (g y) = B x y) :
    ∃ l : List V, l.length ≤ 1 ∧ (∀ u ∈ l, B u u ≠ 0) ∧
      ∀ x : V, g x = l.foldr (fun u y => orthRefl B u y) x := by
  have hpos : 0 < Module.finrank K V := by omega
  obtain ⟨v, hv⟩ := exists_anisotropic hSymm hND hpos
  have hv0 : v ≠ 0 := fun h => hv (by simp [h])
  have htop : K ∙ v = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hv0, hfin]
  have hmem : ∀ x : V, x ∈ K ∙ v := fun x => by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hmem (g v))
  have hcc : c * c = 1 := by
    have h := hIso v v
    rw [← hc] at h
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    have h' : (c * c) * B v v = 1 * B v v := by
      calc (c * c) * B v v = c * (c * B v v) := by ring
        _ = B v v := h
        _ = 1 * B v v := by ring
    exact mul_right_cancel₀ hv h'
  have hc1 : c = 1 ∨ c = -1 := by
    have hfac : (c - 1) * (c + 1) = 0 := by
      calc (c - 1) * (c + 1) = c * c - 1 := by ring
        _ = 0 := by rw [hcc]; ring
    rcases mul_eq_zero.mp hfac with h | h
    · left
      exact sub_eq_zero.mp h
    · right
      calc c = (c + 1) - 1 := by ring
        _ = 0 - 1 := by rw [h]
        _ = -1 := by ring
  rcases hc1 with h1 | hneg
  · refine ⟨[], by simp, by simp, ?_⟩
    intro x
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hmem x)
    simp only [List.foldr_nil]
    calc g (a • v) = a • g v := by rw [map_smul]
      _ = a • (c • v) := by rw [hc]
      _ = a • v := by rw [h1]; simp
  · refine ⟨[v], by simp, ?_, ?_⟩
    · intro u hu
      rw [List.mem_singleton.mp hu]
      exact hv
    · intro x
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hmem x)
      rw [List.foldr_cons, List.foldr_nil]
      have hL : g (a • v) = -(a • v) := by
        calc g (a • v) = a • g v := by rw [map_smul]
          _ = a • (c • v) := by rw [hc]
          _ = -(a • v) := by
                rw [hneg]
                have hnegv : ((-1 : K) • v) = -v := by rw [neg_smul, one_smul]
                rw [hnegv, smul_neg]
      have hR : orthRefl B v (a • v) = -(a • v) := by
        rw [map_smul, orthRefl_self hv, smul_neg]
      rw [hL, hR]
