/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBaseBounds

/-! Two-sided estimates for the order of the design in the adjusted base. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


theorem Adjusted.order_low (a : Adjusted t d u) : t^13219000 ≤ momentOrder u d := by
  have y := a.huge
  have p := a.floor_log
  have q := a.top_log
  have k : Nat.log u d+1 ≤ 1503779+(powerLength u d+20)+2 := by
    unfold powerLength
    omega
  have b := a.floor.trans ((Nat.lt_pow_succ_log_self (by omega : 1 < u) d).le.trans
    (Nat.pow_le_pow_right (by omega) k))
  rw [pow_add u (1503779+(powerLength u d+20)) 2,pow_add u 1503779 (powerLength u d+20),mul_assoc] at b
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < u) 2)
  refine le_trans ?_ (Nat.le_of_mul_le_mul_left b (pow_pos (by omega) _))
  refine (Nat.mul_le_mul_left _ (a.up (by decide : 120*2 ≤ 4*999))).trans ?_
  rw [← pow_add]

theorem Adjusted.order_high (a : Adjusted t d u) : momentOrder u d ≤ t^13220000 := by
  have y := a.huge
  have p := a.floor_log
  have k : 1503779+(powerLength u d+20) ≤ Nat.log u d := by unfold powerLength; omega
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (by omega : 0 < u) 1503779)
  rw [momentOrder,← pow_add]
  exact (Nat.pow_le_pow_right (by omega) k).trans ((Nat.pow_log_le_self _ a.dim_pos.ne').trans a.top)

theorem Adjusted.fee (a : Adjusted t d u) : (tower t 22820000)⁻¹ ≤ (tower u 758469)⁻¹ := by
  apply inv_anti₀ (tower_pos _ _)
  rw [← height_cast,← height_cast]
  exact Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) (a.up (by decide)))

end Front
end BGT.Gap.Power.Rotations
