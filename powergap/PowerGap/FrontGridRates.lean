/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGridBill

/-! Two explicit budgets for the power tests at ratio 15 to 7. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


theorem Earlier.middle_bill (old : Earlier H) (start : H ≤ t)
    (big : 120000000 ≤ t) (low : t^53999000 < d) (dim : d ≤ t^58260000) :
    BandBill t d 11500000 20020004 := by
  refine band_bill (r:=20020000) big low dim (by decide) (by decide) ?_
  intro e l h
  exact old.grid big start (by omega) (by omega) (by omega) (by omega) le_rfl

theorem Prior.long_bill (cp : Prior H 1506598 4506600) (start : H ≤ t)
    (big : 120000000 ≤ t) (low : t^53999000 < d) (dim : d ≤ t^58260000) :
    BandBill t d 13200000 9480004 := by
  refine band_bill (r:=9480000) big low dim (by decide) (by decide) ?_
  intro e l h
  exact cp.grid big start (by omega) (by omega) (by omega) (by omega) le_rfl

end Front
end BGT.Gap.Power.Rotations
