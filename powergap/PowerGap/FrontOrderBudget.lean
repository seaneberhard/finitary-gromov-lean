/- Lean proofs for the group growth gap, adapted 26 December 2026 from PowerGap.PathBudget.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FrontFullRemoval

/-! Allow a fixed number of repetitions on each path of the tensor expansion. Lowering the order does not reset the allowance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Front
open Sketch

set_option exponentiation.threshold 400000000
variable {t q n m r : ℕ} {ε : ℝ}

def orderLoss (t q r : ℕ) : ℝ :=
  (tower t 5)^q*((tower t 22825000)⁻¹+(5/6)^r)



theorem order_min (t q r : ℕ) : (tower t 22825000)⁻¹ ≤ orderLoss t q r :=
  (le_add_of_nonneg_right (pow_nonneg (by norm_num : (0:ℝ) ≤ 5/6) r)).trans
    (le_mul_of_one_le_left (add_nonneg (inv_nonneg.mpr (tower_pos _ _).le)
      (pow_nonneg (by norm_num) r)) (one_le_pow₀ (tower_one _ _)))

theorem order_positive (t q r : ℕ) : 0 < orderLoss t q r :=
  (inv_pos.mpr (tower_pos _ _)).trans_le (order_min _ _ _)

theorem order_recur (t q r : ℕ) :
    (5/6:ℝ)*orderLoss t q r ≤ orderLoss t q (r+1) := by
  rw [orderLoss,orderLoss,mul_left_comm,pow_succ' (5/6:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (tower_pos _ _).le _)
  linarith only [inv_pos.mpr (tower_pos t 22825000)]

theorem order_pay (t q r m : ℕ) :
    2*(tower t 22825000)⁻¹+(m:ℝ)*(6*orderLoss t q (r+1))+
      2/3*(slotCost m*orderLoss t q r) ≤ slotCost m*orderLoss t q (r+1) := by
  have u : 0 ≤ slotCost m := by unfold slotCost; positivity
  have a := mul_le_mul_of_nonneg_left (order_recur t q r) u
  unfold slotCost at a ⊢
  linarith only [a,order_min t q (r+1),order_positive t q (r+1),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (order_positive t q (r+1)).le]

theorem order_start (t q m : ℕ) : 2 ≤ slotCost m*orderLoss t q 0 := by
  have a : 1 ≤ orderLoss t q 0 := by
    rw [orderLoss,pow_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (tower_one _ _))
      (le_add_of_nonneg_left (inv_nonneg.mpr (tower_pos _ _).le))
  have k : 2 ≤ slotCost m := by unfold slotCost; linarith only [Nat.cast_nonneg (α := ℝ) m]
  exact k.trans (le_mul_of_one_le_right ((by norm_num : (0:ℝ) ≤ 2).trans k) a)

theorem order_spend (big : 6000001 ≤ t) (dn : (n:ℝ) ≤ tower t 4)
    (dm : (m:ℝ) ≤ tower t 4) (q r : ℕ) :
    n*(slotCost m*orderLoss t q r) ≤ orderLoss t (q+1) r := by
  have b : 1 ≤ tower t 4 := tower_one _ _
  have w : 52 ≤ tower t 4 := (by norm_num : (52:ℝ) ≤ 80000).trans (tower_big big _ (by decide))
  have f : slotCost m ≤ (tower t 4)^2 := by
    unfold slotCost
    nlinarith only [dm,b,w]
  have k := (mul_le_mul dn f (show 0 ≤ slotCost m by unfold slotCost; positivity)
    (tower_pos _ _).le).trans ((pow_succ' _ 2).symm.le.trans
      (tower_raise big (by decide : 4 < 5) (by omega)))
  rw [← mul_assoc,show orderLoss t (q+1) r = tower t 5*orderLoss t q r by
    simp only [orderLoss,pow_succ',mul_assoc]]
  exact mul_le_mul_of_nonneg_right k (order_positive _ _ _).le

end Front
end BGT.Gap.Power.Rotations
