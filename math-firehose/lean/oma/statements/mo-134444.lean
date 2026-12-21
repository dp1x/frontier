import Mathlib

/-!
# The norm on an Lp space

Source: https://mathoverflow.net/questions/134444
Credit: @vince-gonzalez

The post compares the space of continuous $L^p$ functions on $\mathbb{R}^d$ with the
Triebel-Lizorkin scale, asking which inclusions hold between them.

Formalized here is the normed structure of the space on one side of that comparison: for an exponent
at least one, the $L^p$ space of a measure is a normed group, so the triangle inequality holds and
the norm is non-negative. These are what make the inclusion questions the post asks about
meaningful as continuous embeddings.

NOT captured: continuity of the functions, the Triebel-Lizorkin spaces $F^{p,q}_\alpha$, the
specific inclusions, and the restriction to $\mathbb{R}^d$.
-/

namespace OMA.S_mo_134444

theorem main : ∀ (α : Type) [MeasurableSpace α] (mu : MeasureTheory.Measure α)
    (p : ENNReal) [Fact (1 ≤ p)] (f g : MeasureTheory.Lp ℝ p mu),
    ‖f + g‖ ≤ ‖f‖ + ‖g‖ ∧ 0 ≤ ‖f‖ := by
  sorry

end OMA.S_mo_134444
