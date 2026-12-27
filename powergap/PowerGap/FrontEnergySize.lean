/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontEnergyGap

/-! The number of words survives every intermediate doubling of the loss. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


theorem charge_bound (p : m ≤ j) :
    charges t k m ≤ 2^j*(k+t^4) := by
  have s := charges_id t k m
  exact (Nat.le.intro s).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) p))

theorem charge_three (room : 2^j*(k+t^4)+2 ≤ H) (p : m ≤ j)
    (size : 2^H ≤ n) (cost : n ≤ 2^charges t k m*l) :
    3 ≤ l := by
  have b := charge_bound (k:=k) (t:=t) p
  have a := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show charges t k m+2 ≤ H by omega)).trans (size.trans cost)
  rw [pow_add] at a
  exact le_trans (by decide : 3 ≤ 2^2) (Nat.le_of_mul_le_mul_left a (by positivity))

end Front
end BGT.Gap.Power.Rotations
