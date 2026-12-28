import Solution.TrigClassic.Helpers

open scoped BigOperators

namespace TrigClassic

noncomputable def rC1 (x : ℝ) : ℝ := Real.cos x - (1 - x ^ 2 / 2)
noncomputable def rS1 (x : ℝ) : ℝ := Real.sin x - (x - x ^ 3 / 6)
noncomputable def rC2 (x : ℝ) : ℝ := (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x
noncomputable def rS2 (x : ℝ) : ℝ := (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x
noncomputable def rC3 (x : ℝ) : ℝ :=
  Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)
noncomputable def rS3 (x : ℝ) : ℝ :=
  Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)

lemma deriv_rC1 (x : ℝ) : deriv rC1 x = x - Real.sin x := by
  unfold rC1
  simp (disch := fun_prop)
  ring

lemma deriv_rS1 (x : ℝ) : deriv rS1 x = rC1 x := by
  unfold rS1 rC1
  simp (disch := fun_prop)
  ring

lemma deriv_rC2 (x : ℝ) : deriv rC2 x = rS1 x := by
  unfold rC2 rS1
  simp (disch := fun_prop)
  ring

lemma deriv_rS2 (x : ℝ) : deriv rS2 x = rC2 x := by
  unfold rS2 rC2
  simp (disch := fun_prop)
  ring

lemma deriv_rC3 (x : ℝ) : deriv rC3 x = rS2 x := by
  unfold rC3 rS2
  simp (disch := fun_prop)
  ring

lemma deriv_rS3 (x : ℝ) : deriv rS3 x = rC3 x := by
  unfold rS3 rC3
  simp (disch := fun_prop)
  ring

lemma rC1_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ rC1 x := by
  have hmono : ∀ t, 0 ≤ t → 0 ≤ rC1 t := by
    apply nonneg_Ici_of_deriv_nonneg (f := rC1)
    · unfold rC1; fun_prop
    · unfold rC1; fun_prop
    · intro y hy
      rw [interior_Ici] at hy
      rw [deriv_rC1 y]
      exact sub_nonneg.mpr (Real.sin_le (le_of_lt hy))
    · dsimp [rC1]
      norm_num
  exact hmono x hx

lemma rS1_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ rS1 x := by
  have hmono : ∀ t, 0 ≤ t → 0 ≤ rS1 t := by
    apply nonneg_Ici_of_deriv_nonneg (f := rS1)
    · unfold rS1; fun_prop
    · unfold rS1; fun_prop
    · intro y hy
      rw [interior_Ici] at hy
      rw [deriv_rS1 y]
      exact rC1_nonneg y (le_of_lt hy)
    · dsimp [rS1]
      norm_num
  exact hmono x hx

lemma rC2_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ rC2 x := by
  have hmono : ∀ t, 0 ≤ t → 0 ≤ rC2 t := by
    apply nonneg_Ici_of_deriv_nonneg (f := rC2)
    · unfold rC2; fun_prop
    · unfold rC2; fun_prop
    · intro y hy
      rw [interior_Ici] at hy
      rw [deriv_rC2 y]
      exact rS1_nonneg y (le_of_lt hy)
    · dsimp [rC2]
      norm_num
  exact hmono x hx

lemma rS2_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ rS2 x := by
  have hmono : ∀ t, 0 ≤ t → 0 ≤ rS2 t := by
    apply nonneg_Ici_of_deriv_nonneg (f := rS2)
    · unfold rS2; fun_prop
    · unfold rS2; fun_prop
    · intro y hy
      rw [interior_Ici] at hy
      rw [deriv_rS2 y]
      exact rC2_nonneg y (le_of_lt hy)
    · dsimp [rS2]
      norm_num
  exact hmono x hx

lemma rC3_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ rC3 x := by
  have hmono : ∀ t, 0 ≤ t → 0 ≤ rC3 t := by
    apply nonneg_Ici_of_deriv_nonneg (f := rC3)
    · unfold rC3; fun_prop
    · unfold rC3; fun_prop
    · intro y hy
      rw [interior_Ici] at hy
      rw [deriv_rC3 y]
      exact rS2_nonneg y (le_of_lt hy)
    · dsimp [rC3]
      norm_num
  exact hmono x hx

lemma rS3_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ rS3 x := by
  have hmono : ∀ t, 0 ≤ t → 0 ≤ rS3 t := by
    apply nonneg_Ici_of_deriv_nonneg (f := rS3)
    · unfold rS3; fun_prop
    · unfold rS3; fun_prop
    · intro y hy
      rw [interior_Ici] at hy
      rw [deriv_rS3 y]
      exact rC3_nonneg y (le_of_lt hy)
    · dsimp [rS3]
      norm_num
  exact hmono x hx

lemma sin_ge_taylor7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h := rS3_nonneg x hx
  dsimp [rS3] at h
  linarith

end TrigClassic
