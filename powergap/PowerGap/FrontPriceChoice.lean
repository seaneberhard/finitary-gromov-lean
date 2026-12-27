/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPriceArray

/-! Two independent ways to pay for the restrictions in a spectral block. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


theorem Earlier.grid (given : Earlier H) (big : 120000000 ≤ t) (start : H ≤ t)
    (floor : 53000000 ≤ A) (low : 2999941 ≤ x) (time : (x+1)*1013300 ≤ 2999941*22670000)
    (cost : (x+1)*5014624 ≤ 2999941*A) (dim : n ≤ t^x) : GridCovers t n A :=
  price_array big (by decide) (by decide) (by decide : 0 < 5014584) (by decide)
    (by decide) (by decide) floor (fun y ty => given y (start.trans ty)) low time cost dim

theorem Prior.grid (given : Prior H 1506598 4506600) (big : 120000000 ≤ t) (start : H ≤ t)
    (floor : 53000000 ≤ A) (low : 3000000 ≤ x) (time : (x+1)*1506598 ≤ 3000000*22670000)
    (cost : (x+1)*4506604 ≤ 3000000*A) (dim : n ≤ t^x) : GridCovers t n A :=
  price_array big (by decide) (by decide) (by decide : 0 < 4506600) (by decide)
    (by decide) (by decide) floor (fun y ty => given y (start.trans ty)) low time cost dim

end Front
end BGT.Gap.Power.Rotations
