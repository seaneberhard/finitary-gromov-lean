/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PartialMotion

/-! Allow a fixed number of repetitions on each path of the tensor expansion. Lowering the order does not reset the allowance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t q n m r : ℕ} {ε : ℝ}

def pathLoss (t q r : ℕ) : ℝ :=
  (tower t 5)^q*((tower t 1164840)⁻¹+(5/6)^r)

def slotCost (m : ℕ) : ℝ := 16+36*(m:ℝ)

theorem path_min (t q r : ℕ) : (tower t 1164840)⁻¹ ≤ pathLoss t q r :=
  (le_add_of_nonneg_right (pow_nonneg (by norm_num : (0:ℝ) ≤ 5/6) r)).trans
    (le_mul_of_one_le_left (add_nonneg (inv_nonneg.mpr (tower_pos _ _).le)
      (pow_nonneg (by norm_num) r)) (one_le_pow₀ (tower_one _ _)))

theorem path_positive (t q r : ℕ) : 0 < pathLoss t q r :=
  (inv_pos.mpr (tower_pos _ _)).trans_le (path_min _ _ _)

theorem path_recur (t q r : ℕ) :
    (5/6:ℝ)*pathLoss t q r ≤ pathLoss t q (r+1) := by
  rw [pathLoss,pathLoss,mul_left_comm,pow_succ' (5/6:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (tower_pos _ _).le _)
  linarith only [inv_pos.mpr (tower_pos t 1164840)]

theorem path_pay (t q r m : ℕ) :
    2*(tower t 1164840)⁻¹+(m:ℝ)*(6*pathLoss t q (r+1))+
      2/3*(slotCost m*pathLoss t q r) ≤ slotCost m*pathLoss t q (r+1) := by
  have u : 0 ≤ slotCost m := by unfold slotCost; positivity
  have a := mul_le_mul_of_nonneg_left (path_recur t q r) u
  unfold slotCost at a ⊢
  linarith only [a,path_min t q (r+1),path_positive t q (r+1),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (path_positive t q (r+1)).le]

theorem path_start (t q m : ℕ) : 2 ≤ slotCost m*pathLoss t q 0 := by
  have a : 1 ≤ pathLoss t q 0 := by
    rw [pathLoss,pow_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (tower_one _ _))
      (le_add_of_nonneg_left (inv_nonneg.mpr (tower_pos _ _).le))
  have k : 2 ≤ slotCost m := by unfold slotCost; linarith only [Nat.cast_nonneg (α := ℝ) m]
  exact k.trans (le_mul_of_one_le_right ((by norm_num : (0:ℝ) ≤ 2).trans k) a)

theorem path_spend (big : 6000001 ≤ t) (dim : n ≤ t^1164730)
    (parts : (m:ℝ) ≤ power t 1164740) (q r : ℕ) :
    n*(slotCost m*pathLoss t q r) ≤ pathLoss t (q+1) r := by
  have b : 1 ≤ tower t 4 := tower_one _ _
  have w : 52 ≤ tower t 4 := (by norm_num : (52:ℝ) ≤ 80000).trans (tower_big big _ (by decide))
  have dn : (n:ℝ) ≤ tower t 4 :=
    strong_dim big (dim.trans (Nat.pow_le_pow_right (by omega) (by decide))) _ (by decide)
  have dm : (m:ℝ) ≤ tower t 4 := parts.trans (polynomial_le_tower big (by decide) _ (by decide))
  have f : slotCost m ≤ (tower t 4)^2 := by
    unfold slotCost
    nlinarith only [dm,b,w]
  have k := (mul_le_mul dn f (show 0 ≤ slotCost m by unfold slotCost; positivity)
    (tower_pos _ _).le).trans ((pow_succ' _ 2).symm.le.trans
      (tower_raise big (by decide : 4 < 5) (by omega)))
  rw [← mul_assoc,show pathLoss t (q+1) r = tower t 5*pathLoss t q r by
    simp only [pathLoss,pow_succ',mul_assoc]]
  exact mul_le_mul_of_nonneg_right k (path_positive _ _ _).le

end Sketch
end BGT.Gap.Power.Rotations
