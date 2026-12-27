/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBaseOrder

/-! The exceptional field space is small enough for short unprojected rows. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


theorem Adjusted.rank (a : Adjusted t d u) (high : t^53999000 < d) (m : r ≤ t^53935000) :
    r ≤ u^(Nat.log u d-2000) := by
  have y := a.huge
  have k := a.floor_log
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < u) 2001)
  rw [← pow_add,show Nat.log u d-2000+2001=Nat.log u d+1 by omega]
  refine le_trans ?_ (Nat.lt_pow_succ_log_self (by omega : 1 < u) d).le
  refine (Nat.mul_le_mul m (a.up (by decide : 120*2001 ≤ 4*64000))).trans ?_
  rw [← pow_add]
  exact high.le

theorem Adjusted.small (a : Adjusted t d u) : 10*u^1+17 ≤ momentOrder u d := by
  have y := a.huge
  refine le_trans ?_ ((a.up (by decide : 120*2 ≤ 4*13219000)).trans a.order_low)
  rw [pow_one]
  nlinarith only [y]

theorem Adjusted.tight (a : Adjusted t d u) : 2*(power u 2)⁻¹ ≤ 1/10^40 := by
  have b : 120000000 ≤ t := a.big
  have e : 2*10^40 ≤ u^2 := le_trans (by decide : 2*10^40 ≤ 120000000^54)
    ((Nat.pow_le_pow_left b _).trans (a.down (by decide)))
  rw [← div_eq_mul_inv,div_le_div_iff₀ (power_pos a.huge _) (by norm_num : (0:ℝ) < 10^40),
    one_mul,power]
  exact_mod_cast e

end Front
end BGT.Gap.Power.Rotations
