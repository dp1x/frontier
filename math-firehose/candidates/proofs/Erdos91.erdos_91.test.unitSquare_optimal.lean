import FormalConjectures.ErdosProblems.«91»

-- Problem: Erdős Problem 91 — unitSquare optimal
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/91.lean:125 (declaration Erdos91.erdos_91.test.unitSquare_optimal)
-- Credit: @dp1x (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Finset EuclideanGeometry Erdos91

private lemma dist_sq_eq_coords (x y : ℝ²) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

theorem OMA.solution : type_of% @Erdos91.erdos_91.test.unitSquare_optimal := by
  have hcard : unitSquare.card = 4 := by
    simp [unitSquare, Finset.mem_insert, Finset.mem_singleton]
  have hdeq : ∀ {x y : ℝ²} {d : ℝ}, 0 ≤ d →
      (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = d ^ 2 → dist x y = d := fun hd h =>
    (sq_eq_sq₀ dist_nonneg hd).mp (by rw [dist_sq_eq_coords, h])
  have hdist : distinctDistances unitSquare = 2 := by
    unfold distinctDistances distanceSet
    have hd : ∀ a ∈ unitSquare, ∀ b ∈ unitSquare, a ≠ b →
        dist a b = 1 ∨ dist a b = Real.sqrt 2 := by
      intro a ha b hb hab
      simp only [unitSquare, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hab
        | (left; apply hdeq (by norm_num); simp; done)
        | (right; apply hdeq (Real.sqrt_nonneg 2); simp; norm_num)
    have himg : unitSquare.offDiag.image (fun p : ℝ² × ℝ² => dist p.1 p.2) = {1, Real.sqrt 2} := by
      ext d
      simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩; exact hd a ha b hb hab
      · rintro (rfl | rfl)
        · exact ⟨⟨!₂[0, 0], !₂[1, 0]⟩, by simp [unitSquare], hdeq (by norm_num) (by simp)⟩
        · exact ⟨⟨!₂[0, 0], !₂[1, 1]⟩, by simp [unitSquare],
            hdeq (Real.sqrt_nonneg 2) (by simp; norm_num)⟩
    rw [himg, Finset.card_pair]
    exact fun h => by have := congrArg (· ^ 2) h; norm_num at this
  have hmin : minimalDistinctDistances ℝ² 4 = 2 := by
    unfold minimalDistinctDistances
    apply le_antisymm
    · exact Nat.sInf_le ⟨unitSquare, hcard, hdist⟩
    · apply le_csInf
      · exact ⟨_, unitSquare, hcard, rfl⟩
      rintro m ⟨A, hA4, hm⟩
      by_contra hlt
      have hm1 : distinctDistances A ≤ 1 := by omega
      obtain ⟨p₀, p₁, p₂, p₃, h01, h02, h03, h12, h13, h23, hA⟩ := Finset.card_eq_four.mp hA4
      have hpair_sq : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
          (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = dist p₀ p₁ ^ 2 := fun x hx y hy hxy => by
        rw [← dist_sq_eq_coords, Finset.card_le_one.mp (by simpa [distinctDistances, distanceSet] using hm1)
          (dist x y) (Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩)
          (dist p₀ p₁) (Finset.mem_image.mpr ⟨(p₀, p₁), Finset.mem_offDiag.mpr
            ⟨by simp [hA], by simp [hA], h01⟩, rfl⟩)]
      have hno4 : ∀ u₀ u₁ v₀ v₁ w₀ w₁ d : ℝ, 0 < d →
          u₀ ^ 2 + u₁ ^ 2 = d ^ 2 → v₀ ^ 2 + v₁ ^ 2 = d ^ 2 → w₀ ^ 2 + w₁ ^ 2 = d ^ 2 →
          (u₀ - v₀) ^ 2 + (u₁ - v₁) ^ 2 = d ^ 2 → (u₀ - w₀) ^ 2 + (u₁ - w₁) ^ 2 = d ^ 2 →
          (v₀ - w₀) ^ 2 + (v₁ - w₁) ^ 2 = d ^ 2 → False := by
        intro u₀ u₁ v₀ v₁ w₀ w₁ d hd hu hv hw huv huw hvw
        have huv' : u₀ * v₀ + u₁ * v₁ = d ^ 2 / 2 := by linarith
        have huw' : u₀ * w₀ + u₁ * w₁ = d ^ 2 / 2 := by linarith
        have hvw' : v₀ * w₀ + v₁ * w₁ = d ^ 2 / 2 := by linarith
        set a := u₀ * v₁ - u₁ * v₀; set b := v₀ * w₁ - v₁ * w₀; set c := w₀ * u₁ - w₁ * u₀
        have ha : 2 * d ^ 2 * a = 0 := by
          linear_combination -3 * a * hw + b * hu + c * hv -
            (3 * b - a) * huw' - (3 * c - a) * hvw' + (b + c) * huv'
        have ha0 : a = 0 := (mul_eq_zero.mp ha).resolve_left (by positivity)
        have hlag : a ^ 2 + (u₀ * v₀ + u₁ * v₁) ^ 2 = (u₀ ^ 2 + u₁ ^ 2) * (v₀ ^ 2 + v₁ ^ 2) := by
          ring
        rw [ha0, huv', hu, hv] at hlag
        linarith only [hlag, pow_pos hd 4]
      exact hno4 (p₁ 0 - p₀ 0) (p₁ 1 - p₀ 1) (p₂ 0 - p₀ 0) (p₂ 1 - p₀ 1)
        (p₃ 0 - p₀ 0) (p₃ 1 - p₀ 1) (dist p₀ p₁) (dist_pos.mpr h01)
        (hpair_sq p₁ (by simp [hA]) p₀ (by simp [hA]) h01.symm)
        (hpair_sq p₂ (by simp [hA]) p₀ (by simp [hA]) h02.symm)
        (hpair_sq p₃ (by simp [hA]) p₀ (by simp [hA]) h03.symm)
        (by linear_combination hpair_sq p₁ (by simp [hA]) p₂ (by simp [hA]) h12)
        (by linear_combination hpair_sq p₁ (by simp [hA]) p₃ (by simp [hA]) h13)
        (by linear_combination hpair_sq p₂ (by simp [hA]) p₃ (by simp [hA]) h23)
  exact ⟨hcard, by rw [hdist, hmin]⟩
