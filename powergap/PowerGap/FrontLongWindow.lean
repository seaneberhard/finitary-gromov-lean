/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontArcBill

/-! Choose an integer window for the long projected rows. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


theorem Adjusted.window (a : Adjusted t d u) :
    ∃ h : ℕ, h ≤ 500000 ∧ t^13200006 ≤ u^h ∧ 10*u^h+17 ≤ momentOrder u d := by
  have b := a.big
  have v := a.huge
  have y := Nat.lt_pow_succ_log_self (by omega : 1 < u) (t^13200006)
  refine ⟨_,?_,y.le,?_⟩
  · have e : t^13200006 < u^500000 :=
      (Nat.pow_lt_pow_right (by omega : 1 < t) (by decide : 13200006 < 13200007)).trans_le
        (a.down (by decide))
    have w := Nat.log_lt_of_lt_pow (show t^13200006 ≠ 0 by positivity) e
    omega
  have q : u^(Nat.log u (t^13200006)+1) ≤ t^13200037 := by
    rw [pow_succ]
    have f : u ≤ t^31 := by simpa only [pow_one] using (a.up (by decide : 120*1 ≤ 4*31))
    exact (Nat.mul_le_mul (Nat.pow_log_le_self _ (by positivity)) f).trans_eq (pow_add _ _ _).symm
  have w : 0 < t^13200037 := by positivity
  have z := Nat.mul_le_mul_right (t^13200037) (show 27 ≤ t by omega)
  rw [← pow_succ'] at z
  change 27*t^13200037 ≤ t^13200038 at z
  exact le_trans (by omega : 10*u^(Nat.log u (t^13200006)+1)+17 ≤ t^13200038)
    ((Nat.pow_le_pow_right (by omega) (by decide : 13200038 ≤ 13219000)).trans a.order_low)

end Front
end BGT.Gap.Power.Rotations
