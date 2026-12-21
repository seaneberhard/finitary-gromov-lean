/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalFitCount

/-! Count the labels retained through a simultaneous cover and transfer. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 90000000
variable {u t d x y z q a b : ℕ}

theorem terminal_price (big : 4 ≤ u) (bp : 0 < b) (tm : t^4 ≤ u)
    (dim : t^16*d ≤ b) (price : a*q ≤ b)
    (init : 2^(u^3*b) ≤ x^u) (coarse : x ≤ y*(2^a)^q)
    (move : y ≤ z^(t^4)*2^(t^16*d)) : 2^b ≤ z := by
  by_contra! h
  have bound := init.trans (Nat.pow_le_pow_left
    (coarse.trans (Nat.mul_le_mul_right _ (move.trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left h.le _))))) u)
  rw [← pow_mul,← pow_add,← pow_mul,← pow_add,← pow_mul] at bound
  have first : b*t^4+t^16*d+a*q ≤ (u+2)*b := by
    rw [add_mul,mul_comm u,two_mul]
    have g := Nat.mul_le_mul_left b tm
    omega
  have last : u+2 < u^2 := by nlinarith
  have lim := Nat.mul_lt_mul_of_pos_right (first.trans_lt
    (Nat.mul_lt_mul_of_pos_right last bp)) (show 0 < u by omega)
  rw [mul_right_comm (u^2),← pow_succ] at lim
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) lim).not_ge bound

end Sketch
end BGT.Gap.Power.Rotations
