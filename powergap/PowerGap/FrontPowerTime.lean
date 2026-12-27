/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPowerMass

/-! A polynomial number of powers inside one increment of the height index. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


def orderCap (t : ℕ) := t^13200000
def orderTime (t : ℕ) := orderCap t ^ 757662

theorem order_small (big : 120000000 ≤ t) : orderCap t ≤ (t^18)^757661 := by
  rw [orderCap,← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem order_bound (big : 120000000 ≤ t) {i r : ℕ} (lo : 3 ≤ j) (v : j < k)
    (u : r ≤ orderTime t) (h : i ≤ orderCap t*orderCap t) (n : ℕ) :
    r*i*(heightN t j*n) ≤ heightN t k*n := by
  have e := Nat.mul_le_mul u h
  rw [orderTime,orderCap,← pow_mul,← pow_add,← pow_add] at e
  exact move_index big lo v e (le_trans
    (by decide : 13200000*757662+(13200000+13200000) ≤ 120000000^2)
    (Nat.pow_le_pow_left big 2)) n

end Front
end BGT.Gap.Power.Rotations
