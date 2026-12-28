/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLayerSize
public import PowerGap.FrontLayerBudget
public import PowerGap.FrontSixthHit

/-! The dimension and splitting parameters for this row. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

theorem seventh_shape : Shape 64380000 62925000 25723170 := by
  constructor <;> decide

end Front
end BGT.Gap.Power.Rotations
