import Solution.Alzer.Minimizer
import Solution.Alzer.Equality

open scoped BigOperators

namespace Alzer

theorem alzer_ky_fan_aux {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i : Fin n, 0 < x i ∧ x i ≤ 1 / 2) :
    let y : Fin n → ℝ := fun i => 1 - x i
    akA y - akG y ≤ akA x - akG x ∧
    (akA y - akG y = akA x - akG x ↔ ∀ i j : Fin n, x i = x j) := by
  classical
  change akA (fun i => 1 - x i) - akG (fun i => 1 - x i) ≤ akA x - akG x ∧
    (akA (fun i => 1 - x i) - akG (fun i => 1 - x i) = akA x - akG x ↔
      ∀ i j : Fin n, x i = x j)
  obtain ⟨z0, hz0K, hz0min⟩ := exists_minimizer hn x hx
  have hz0const : ∀ i j, z0 i = z0 j := minimizer_constant hn x hx hz0K hz0min
  have hz0pos : ∀ i, 0 < z0 i := no_zero hn x hx hz0K hz0min
  let c : ℝ := z0 ⟨0, hn⟩
  have hz0_eq_c : ∀ i, z0 i = c := fun i => hz0const i ⟨0, hn⟩
  have hc_pos : 0 < c := hz0pos ⟨0, hn⟩
  have hc_le_half : c ≤ 1 / 2 := (hz0K.1 ⟨0, hn⟩).2
  have hc_eq_akA : c = akA x := by
    have hsumz : (∑ i : Fin n, z0 i) = (n : ℝ) * c := by
      calc
        (∑ i : Fin n, z0 i) = ∑ _i : Fin n, c :=
          Finset.sum_congr rfl fun i _ => hz0_eq_c i
        _ = (n : ℝ) * c := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsumx : (∑ i : Fin n, x i) = (n : ℝ) * c := by
      rw [← hz0K.2]
      exact hsumz
    have hnRne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    unfold akA
    rw [hsumx, mul_comm (n : ℝ) c]
    exact (mul_div_cancel_right₀ c hnRne).symm
  have hF_z0 : F z0 = 1 - 2 * c := by
    dsimp [F]
    have h1 : akG z0 = c := by
      have hzfun : z0 = fun _ : Fin n => c := funext hz0_eq_c
      rw [hzfun]
      exact akG_const hn c (le_of_lt hc_pos)
    have h2 : akG (fun i => 1 - z0 i) = 1 - c := by
      have hyfun : (fun i => 1 - z0 i) = fun _ : Fin n => 1 - c := by
        funext i
        rw [hz0_eq_c i]
      rw [hyfun]
      exact akG_const hn (1 - c) (by linarith)
    rw [h1, h2]
    ring
  have hFz0A : F z0 = 1 - 2 * akA x := by
    rw [hF_z0, hc_eq_akA]
  have hAyAx : akA (fun i => 1 - x i) - akA x = 1 - 2 * akA x := by
    rw [akA_one_sub hn x]
    ring
  have hx_mem : x ∈ K x :=
    ⟨fun i => ⟨le_of_lt (hx i).1, (hx i).2⟩, rfl⟩
  have hmin_le : F z0 ≤ F x :=
    (Filter.eventually_principal.mp hz0min) x hx_mem
  have hUpper : akA (fun i => 1 - x i) - akG (fun i => 1 - x i) ≤
      akA x - akG x := by
    have hmin_le' : F z0 ≤ F x := hmin_le
    rw [hFz0A] at hmin_le'
    dsimp [F] at hmin_le'
    linarith [hmin_le', hAyAx]
  refine ⟨hUpper, ?_⟩
  constructor
  · intro hEq
    have hFx_eq : F x = F z0 := by
      dsimp [F] at hFz0A ⊢
      linarith [hEq, hAyAx, hFz0A]
    have hxmin : IsMinOn F (K x) x := by
      refine Filter.eventually_principal.mpr ?_
      intro q hq
      have hz0q : F z0 ≤ F q := (Filter.eventually_principal.mp hz0min) q hq
      linarith [hFx_eq, hz0q]
    exact minimizer_constant hn x hx hx_mem hxmin
  · intro hconst
    let c0 : ℝ := x ⟨0, hn⟩
    have hx0pos : 0 < c0 := (hx ⟨0, hn⟩).1
    have hx0_le : c0 ≤ 1 / 2 := (hx ⟨0, hn⟩).2
    have hxconst : ∀ i, x i = c0 := fun i => hconst i ⟨0, hn⟩
    have hyconst : ∀ i, 1 - x i = 1 - c0 := fun i => by rw [hxconst i]
    have hAkx : akA x = c0 := by
      have hsumx : (∑ i : Fin n, x i) = (n : ℝ) * c0 := by
        calc
          (∑ i : Fin n, x i) = ∑ _i : Fin n, c0 :=
            Finset.sum_congr rfl fun i _ => hxconst i
          _ = (n : ℝ) * c0 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold akA
      rw [hsumx, mul_comm (n : ℝ) c0]
      have hnR0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
      exact (mul_div_cancel_right₀ c0 hnR0).symm
    have hAky : akA (fun i => 1 - x i) = 1 - c0 := by
      rw [akA_one_sub hn x, hAkx]
    have hGx : akG x = c0 := by
      have hxfun : x = fun _ : Fin n => c0 := funext hxconst
      rw [hxfun]
      exact akG_const hn c0 (le_of_lt hx0pos)
    have hGy : akG (fun i => 1 - x i) = 1 - c0 := by
      have hyfun : (fun i => 1 - x i) = fun _ : Fin n => 1 - c0 := funext hyconst
      rw [hyfun]
      exact akG_const hn (1 - c0) (by linarith)
    rw [hAky, hGy, hAkx, hGx]
    ring

end Alzer
