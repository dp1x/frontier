import Solution.Alzer.Path
import Solution.Alzer.NoZero

open scoped BigOperators
open scoped Topology

namespace Alzer

lemma hasDerivAt_akG_bump {n : ℕ} (hn : 0 < n) (i j : Fin n) (hij : i ≠ j)
    (z : Fin n → ℝ) (hzpos : ∀ k, 0 < z k) :
    HasDerivAt (fun ε => akG (bumpPath i j z ε))
      (akG z * ((z i)⁻¹ - (z j)⁻¹) / (n : ℝ)) 0 := by
  classical
  let M : ℝ := ∏ k ∈ (Finset.univ.erase i).erase j, z k
  have hM_pos : 0 < M := by
    dsimp [M]
    exact Finset.prod_pos fun k _ => hzpos k
  have hP0_eq : (∏ k : Fin n, z k) = z i * z j * M := by
    have h := bumpPath_prod_eq i j hij z 0
    have hfun : (fun k : Fin n => bumpPath i j z 0 k) = z := bumpPath_zero i j z
    rw [hfun] at h
    simpa [M] using h
  have hP0_pos : 0 < ∏ k : Fin n, z k := Finset.prod_pos fun k _ => hzpos k
  have hlin_i : HasDerivAt (fun ε : ℝ => z i + ε) 1 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (z i)).add (hasDerivAt_id (0 : ℝ))
    have hfun : (fun ε : ℝ => z i + ε) = (fun _ : ℝ => z i) + id := by
      funext ε
      simp
    rw [hfun]
    simpa using h
  have hlin_j : HasDerivAt (fun ε : ℝ => z j - ε) (-1) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (z j)).sub (hasDerivAt_id (0 : ℝ))
    have hfun : (fun ε : ℝ => z j - ε) = (fun _ : ℝ => z j) - id := by
      funext ε
      simp
    rw [hfun]
    simpa using h
  have hprod12 : HasDerivAt (fun ε : ℝ => (z i + ε) * (z j - ε)) (z j - z i) 0 := by
    have h := hlin_i.mul hlin_j
    have hval : 1 * (z j - 0) + (z i + 0) * (-1) = z j - z i := by ring
    rw [hval] at h
    have hfun : (fun ε : ℝ => (z i + ε) * (z j - ε)) =
        (fun ε : ℝ => z i + ε) * (fun ε : ℝ => z j - ε) := by
      funext ε
      rfl
    rw [hfun]
    exact h
  have hprod_path : HasDerivAt (fun ε : ℝ => ∏ k : Fin n, bumpPath i j z ε k)
      ((z j - z i) * M) 0 := by
    have hconst : HasDerivAt (fun _ : ℝ => M) 0 0 := hasDerivAt_const 0 M
    have h := hprod12.mul hconst
    have hfun : (fun ε : ℝ => (z i + ε) * (z j - ε)) * (fun _ : ℝ => M) =
        fun ε : ℝ => ∏ k : Fin n, bumpPath i j z ε k := by
      funext ε
      simp only [Pi.mul_apply]
      exact (bumpPath_prod_eq i j hij z ε).symm
    have hd : ((z j - z i) * M + ((z i + 0) * (z j - 0)) * 0) = (z j - z i) * M := by ring
    rw [hd] at h
    rw [← hfun]
    exact h
  have hPzero_ne : (∏ k : Fin n, bumpPath i j z 0 k) ≠ 0 := by
    rw [show (fun k : Fin n => bumpPath i j z 0 k) = z from bumpPath_zero i j z]
    exact ne_of_gt hP0_pos
  have hpow_deriv := hprod_path.rpow_const (p := (n : ℝ)⁻¹) (Or.inl hPzero_ne)
  have hP0_at : (∏ k : Fin n, bumpPath i j z 0 k) = ∏ k : Fin n, z k := by
    rw [show (fun k : Fin n => bumpPath i j z 0 k) = z from bumpPath_zero i j z]
  have hPsub : (∏ k : Fin n, z k) ^ ((n : ℝ)⁻¹ - 1) =
      (∏ k : Fin n, z k) ^ ((n : ℝ)⁻¹) / (∏ k : Fin n, z k) := by
    rw [Real.rpow_sub hP0_pos, Real.rpow_one]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hzi_ne : z i ≠ 0 := ne_of_gt (hzpos i)
  have hzj_ne : z j ≠ 0 := ne_of_gt (hzpos j)
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  have hderiv_eq : ((z j - z i) * M) * ((n : ℝ)⁻¹) *
      (∏ k : Fin n, bumpPath i j z 0 k) ^ ((n : ℝ)⁻¹ - 1) =
      akG z * ((z i)⁻¹ - (z j)⁻¹) / (n : ℝ) := by
    rw [hP0_at, hPsub]
    unfold akG
    rw [hP0_eq]
    field_simp [hzi_ne, hzj_ne, hM_ne, hn_ne]
  rw [hderiv_eq] at hpow_deriv
  simpa [akG] using hpow_deriv

lemma hasDerivAt_F_bump {n : ℕ} (hn : 0 < n) (i j : Fin n) (hij : i ≠ j)
    (z : Fin n → ℝ) (hzpos : ∀ k, 0 < z k) (hzhalf : ∀ k, z k ≤ 1 / 2) :
    HasDerivAt (fun ε => F (bumpPath i j z ε))
      ((psi (akG z) (akG (fun k => 1 - z k)) (z j) -
        psi (akG z) (akG (fun k => 1 - z k)) (z i)) / (n : ℝ)) 0 := by
  classical
  let w : Fin n → ℝ := fun k => 1 - z k
  have hwpos : ∀ k, 0 < w k := fun k => by
    dsimp [w]
    linarith [hzhalf k]
  have hGx := hasDerivAt_akG_bump hn i j hij z hzpos
  have hGy0 := hasDerivAt_akG_bump hn j i hij.symm w hwpos
  have hcomp_fun : (fun ε => akG (fun k => 1 - bumpPath i j z ε k)) =
      (fun ε => akG (bumpPath j i w ε)) := by
    funext ε
    congr 1
    funext k
    dsimp [w, bumpPath]
    by_cases hkj : k = j
    · rw [hkj]
      rw [bumpPath_at_j hij z ε, bumpPath_at_i j i w ε]
      dsimp [w]
      ring
    · by_cases hki : k = i
      · rw [hki]
        rw [bumpPath_at_i i j z ε, bumpPath_at_j hij.symm w ε]
        dsimp [w]
        ring
      · simp [bumpPath, w, hki, hkj]
  have hGy : HasDerivAt (fun ε => akG (fun k => 1 - bumpPath i j z ε k))
      (akG w * ((w j)⁻¹ - (w i)⁻¹) / (n : ℝ)) 0 := by
    rw [hcomp_fun]
    exact hGy0
  have hFderiv := hGy.sub hGx
  have hD_eq : akG w * ((w j)⁻¹ - (w i)⁻¹) / (n : ℝ) -
      akG z * ((z i)⁻¹ - (z j)⁻¹) / (n : ℝ) =
      (psi (akG z) (akG w) (z j) - psi (akG z) (akG w) (z i)) / (n : ℝ) := by
    dsimp [w]
    unfold psi
    ring
  rw [hD_eq] at hFderiv
  have hfunF : (fun ε => F (bumpPath i j z ε)) =
      (fun ε => akG (fun k => 1 - bumpPath i j z ε k)) -
        (fun ε => akG (bumpPath i j z ε)) := by
    funext ε
    rfl
  rw [hfunF]
  exact hFderiv

theorem psi_le_of_isMinOn {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 < x i ∧ x i ≤ 1 / 2)
    {z : Fin n → ℝ} (hzK : z ∈ K x) (hzmin : IsMinOn F (K x) z)
    (i j : Fin n) (hij : i ≠ j) (hzi_lt : z i < 1 / 2) :
    psi (akG z) (akG (fun k => 1 - z k)) (z i) ≤
      psi (akG z) (akG (fun k => 1 - z k)) (z j) := by
  classical
  have hzpos : ∀ k, 0 < z k := no_zero hn x hx hzK hzmin
  have hzhalf : ∀ k, z k ≤ 1 / 2 := fun k => (hzK.1 k).2
  let Gx : ℝ := akG z
  let Gy : ℝ := akG (fun k => 1 - z k)
  let D : ℝ := (psi Gx Gy (z j) - psi Gx Gy (z i)) / (n : ℝ)
  have hderiv : HasDerivAt (fun ε => F (bumpPath i j z ε)) D 0 :=
    hasDerivAt_F_bump hn i j hij z hzpos hzhalf
  let δ : ℝ := min (1 / 2 - z i) (z j)
  have hδ_pos : 0 < δ := lt_min (by linarith [hzi_lt]) (hzpos j)
  have hzmin' : ∀ q ∈ K x, F z ≤ F q := Filter.eventually_principal.mp hzmin
  have hpath_mem : ∀ t, 0 < t → t < δ → bumpPath i j z t ∈ K x := by
    intro t htpos htlt
    constructor
    · intro k
      by_cases hki : k = i
      · subst hki
        have hup : t < 1 / 2 - z k := lt_of_lt_of_le htlt (min_le_left _ _)
        have hlb : 0 < z k + t := by linarith [hzpos k]
        rw [bumpPath_at_i]
        exact ⟨le_of_lt hlb, by linarith⟩
      · by_cases hkj : k = j
        · subst hkj
          have hup : t < z k := lt_of_lt_of_le htlt (min_le_right _ _)
          have hdown : 0 < z k - t := by linarith [hup]
          rw [bumpPath_at_j hij]
          exact ⟨le_of_lt hdown, by linarith [hzhalf k]⟩
        · have hval : bumpPath i j z t k = z k := by
            simp [bumpPath, hki, hkj]
          rw [hval]
          exact hzK.1 k
    · rw [sum_bumpPath i j hij z t]
      exact hzK.2
  have hev_zero : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (0 : ℝ) ≤ t⁻¹ • (F (bumpPath i j z (0 + t)) - F (bumpPath i j z 0)) := by
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
    have htpos : 0 < t := ht.1
    have htlt : t < δ := ht.2
    have hm : bumpPath i j z t ∈ K x := hpath_mem t htpos htlt
    have hle : F z ≤ F (bumpPath i j z t) := hzmin' _ hm
    have h0 : bumpPath i j z 0 = z := bumpPath_zero i j z
    have hsub : 0 ≤ F (bumpPath i j z t) - F (bumpPath i j z 0) := by
      rw [h0]
      linarith
    rw [zero_add, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr htpos.le) hsub
  have hlim : Filter.Tendsto (fun t : ℝ =>
      t⁻¹ • (F (bumpPath i j z (0 + t)) - F (bumpPath i j z 0)))
      (𝓝[>] (0 : ℝ)) (𝓝 D) := hderiv.tendsto_slope_zero_right
  have hD_nonneg : 0 ≤ D := ge_of_tendsto hlim hev_zero
  have hnRpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmul := mul_nonneg hD_nonneg (le_of_lt hnRpos)
  have hD_mul : D * (n : ℝ) = psi Gx Gy (z j) - psi Gx Gy (z i) := by
    dsimp [D]
    exact div_mul_cancel₀ _ (ne_of_gt hnRpos)
  rw [hD_mul] at hmul
  change psi Gx Gy (z i) ≤ psi Gx Gy (z j)
  linarith

end Alzer
