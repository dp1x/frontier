import Mathlib

/-!
# What are the generators and relations of the conformal cobordism category? (the annulus parameters)

Source: https://mathoverflow.net/questions/412559 (Andi Bauer, 26 December 2021)
Credit: @sobrien032

The question asks: “Is there a presentation of the conformal cobordism category in terms of
generators and relations, labelled by a finite number of real parameters? If not, I'd be happy
with at least some partial insights, like the dimensions of the relevant moduli spaces, or
the generators alone.”

The author asks readers to “please comment and correct” the numbered guesses. Guess 3 is:
“An annulus has a 2-dimensional moduli space, corresponding to the ratio of radius and width,
and the rotation between the two embedded boundary annuli.”

Scope: narrower than the question. main states only the concentric radius-and-rotation normal form for annuli with embedded holomorphic collars in guess 3. The dimension of the full moduli space, the other guesses, the presentation, and the bonus questions are outside this statement.

`main` states that every marked round annulus is isomorphic to one whose two collar
embeddings are complex scalings in round coordinates.

The ratio of the two radii determines the shape of a concentric annulus, and one common
rotation leaves a relative rotation between the two scaling charts. This is the concrete
two-parameter description tested here. The underlying annuli are already round and the
inner radius is normalized to 1 by a common positive scaling. The two boundary components
are labelled, as for an annular cobordism with one input and one output.

As in guess 2, the marking records the maps from standard annuli at the boundary. We use
the unit circle in each chart and take the source collar on the outside of the unit circle
at the inner end and on the inside at the outer end, in accordance with the complex
orientation. Collar embeddings are analytic with analytic inverses on neighborhoods of the
collars. Their boundary circles map onto the corresponding boundary circles, their
one-sided interiors map into the surface interior, and the two images are disjoint.
An isomorphism is a biholomorphism of the interiors extending to a homeomorphism of the
bordered annuli and intertwining the charts. Intertwining on sufficiently thin collars
allows restriction to collar germs. This tests the proposed parameters even when the
chosen thickness of an embedding is discarded.
-/

namespace OMA.S_mo_412559

open Set

/-- The bordered round annulus with normalized inner radius. -/
def borderedAnnulus (R : ℝ) : Set ℂ := {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ R}

/-- The interior of the bordered annulus. -/
def openAnnulus (R : ℝ) : Set ℂ := {z | 1 < ‖z‖ ∧ ‖z‖ < R}

def circle (r : ℝ) : Set ℂ := {z | ‖z‖ = r}

def innerBand (d : ℝ) : Set ℂ := {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 + d}

def outerBand (d : ℝ) : Set ℂ := {z | 1 - d ≤ ‖z‖ ∧ ‖z‖ ≤ 1}

/-- An analytic embedding of a standard collar with a specified boundary circle. -/
def IsCollar (R r : ℝ) (band : Set ℂ) (f : ℂ → ℂ) : Prop :=
  BijOn f (circle 1) (circle r) ∧
  MapsTo f (band \ circle 1) (openAnnulus R) ∧
  AnalyticOnNhd ℂ f band ∧
  ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (f '' band) ∧ LeftInvOn g f band

/-- A round annulus with labelled, analytically embedded collars. -/
structure MarkedAnnulus (R : ℝ) where
  innerWidth : ℝ
  innerWidth_pos : 0 < innerWidth
  outerWidth : ℝ
  outerWidth_pos : 0 < outerWidth
  outerWidth_lt_one : outerWidth < 1
  inner : ℂ → ℂ
  outer : ℂ → ℂ
  inner_collar : IsCollar R 1 (innerBand innerWidth) inner
  outer_collar : IsCollar R R (outerBand outerWidth) outer
  disjoint_collars : Disjoint (inner '' innerBand innerWidth) (outer '' outerBand outerWidth)

/-- The concentric marking uses one complex scaling at each boundary. -/
def Concentric {R : ℝ} (A : MarkedAnnulus R) : Prop :=
  ∃ c b : ℂ, ‖c‖ = 1 ∧ ‖b‖ = R ∧
    EqOn A.inner (fun z => c * z) (innerBand A.innerWidth) ∧
    EqOn A.outer (fun z => b * z) (outerBand A.outerWidth)

/-- A conformal equivalence intertwines the labelled collars after restriction. -/
def CollarEquivalent {R S : ℝ} (A : MarkedAnnulus R) (B : MarkedAnnulus S) : Prop :=
  ∃ F G : ℂ → ℂ,
    MapsTo F (borderedAnnulus R) (borderedAnnulus S) ∧
    MapsTo G (borderedAnnulus S) (borderedAnnulus R) ∧
    InvOn G F (borderedAnnulus R) (borderedAnnulus S) ∧
    ContinuousOn F (borderedAnnulus R) ∧ ContinuousOn G (borderedAnnulus S) ∧
    MapsTo F (openAnnulus R) (openAnnulus S) ∧ MapsTo G (openAnnulus S) (openAnnulus R) ∧
    AnalyticOnNhd ℂ F (openAnnulus R) ∧ AnalyticOnNhd ℂ G (openAnnulus S) ∧
    ∃ d : ℝ, 0 < d ∧ d ≤ A.innerWidth ∧ d ≤ A.outerWidth ∧
      d ≤ B.innerWidth ∧ d ≤ B.outerWidth ∧
      EqOn (F ∘ A.inner) B.inner (innerBand d) ∧
      EqOn (F ∘ A.outer) B.outer (outerBand d)

/-- The proposed radius-and-rotation normal form for marked annuli. -/
theorem main : ∀ R : ℝ, 1 < R → ∀ A : MarkedAnnulus R,
    ∃ (S : ℝ) (_ : 1 < S) (B : MarkedAnnulus S), Concentric B ∧ CollarEquivalent A B := by
  sorry

end OMA.S_mo_412559
