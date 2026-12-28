/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CapPacking
public import PowerGap.FrontExact

/-! A uniform estimate for rotations with an arbitrary product cover. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch ShortProbes Budget
set_option exponentiation.threshold 400000000

theorem covered_unconditional :
    ∃ T : ℕ, 2000000000 ≤ T ∧ ∀ t ≥ T, ∀ y ≥ t,
      CoveredProducts (2^(t^27187999)) (t^63438669) (2^(y^90626670)) (y^90627182) :=
  cover_above earlier_exact prior_exact (le_refl (2^100000))

end Front
end BGT.Gap.Power.Rotations
