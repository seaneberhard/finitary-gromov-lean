/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontChooseBase

/-! The adjusted base gives room for the existing moment estimates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


theorem Adjusted.huge (a : Adjusted t d u) : 6000001 ≤ u :=
  le_trans (by have := a.big; omega : 6000001 ≤ t) ((Nat.le_self_pow (by decide) _).trans a.low)

theorem Adjusted.up (a : Adjusted t d u) (h : 120*i ≤ 4*j) : u^i ≤ t^j := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (Nat.zero_le _)
  rw [← pow_mul,mul_comm i,pow_mul,← pow_mul t j 4]
  refine (Nat.pow_le_pow_left a.high _).trans ?_
  rw [← pow_mul,mul_comm j]
  exact Nat.pow_le_pow_right (by have := a.big; omega) h

theorem Adjusted.down (a : Adjusted t d u) (h : i ≤ 27*j) : t^i ≤ u^j := by
  refine le_trans ?_ (Nat.pow_le_pow_left a.low _)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by have := a.big; omega) h

theorem Adjusted.dim (a : Adjusted t d u) : d ≤ u^3000001 := by
  refine a.top.trans ((Nat.mul_le_mul_left _
    (a.down (by decide : 13220000 ≤ 27*1496222))).trans ?_)
  rw [← pow_add]

theorem Adjusted.floor_log (a : Adjusted t d u) : 1700000 ≤ Nat.log u d := by
  apply Nat.le_log_of_pow_le (by have := a.huge; omega)
  refine le_trans ?_ a.floor
  rw [show 1700000=1503779+196221 by decide,pow_add]
  exact Nat.mul_le_mul_left _ (a.up (by decide))

theorem Adjusted.dim_pos (a : Adjusted t d u) : 0 < d := by
  have h : 0 < t := by have := a.big;omega
  have b : 0 < u := by have := a.huge;omega
  exact lt_of_lt_of_le (by positivity) a.floor

theorem Adjusted.top_log (a : Adjusted t d u) : Nat.log u d ≤ 2100000 := by
  apply le_of_not_gt
  intro k
  have h := Nat.pow_lt_pow_right (by have := a.huge;omega : 1 < u) k
  refine h.not_ge ((Nat.pow_log_le_self u a.dim_pos.ne').trans (a.top.trans ?_))
  rw [show 2100000=1503779+596221 by decide,pow_add]
  exact Nat.mul_le_mul_left _ (a.down (by decide))

end Front
end BGT.Gap.Power.Rotations
