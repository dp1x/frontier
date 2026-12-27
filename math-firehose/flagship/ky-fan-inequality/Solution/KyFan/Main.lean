import Solution.KyFan.LowerEq
import Solution.KyFan.LowerLe
import Solution.KyFan.Upper

namespace KyFan

theorem ky_fan_wang_wang_aux {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i : Fin n, 0 < x i ∧ x i ≤ 1 / 2) :
    let y : Fin n → ℝ := fun i => 1 - x i
    (kfG x / kfG y ≤ kfA x / kfA y) ∧
    (kfG x / kfG y = kfA x / kfA y ↔ ∀ i j : Fin n, x i = x j) ∧
    (kfH x / kfH y ≤ kfG x / kfG y) ∧
    (kfH x / kfH y = kfG x / kfG y ↔ ∀ i j : Fin n, x i = x j) := by
  have hu := ky_fan_upper hn x hx
  have hl := ky_fan_lower_le hn x hx
  have he := ky_fan_lower_eq hn x hx
  dsimp only
  exact ⟨hu.1, hu.2, hl, he⟩

end KyFan
