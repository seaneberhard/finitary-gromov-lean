/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SieveScales

/-! Scale comparisons for resolving a cluster and for suppressing a determinant. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1200000
variable {t d e n j i k m l r M L H a : ℕ}

theorem arcRadius_fit (big : 600001 ≤ t) :
    2+arcRadius t/4 ≤ 2^(t^18002)*(arcRadius t/4) := by
  have y : (9:ℝ) ≤ tower t 18002*arcRadius t := by
    rw [arcRadius,← div_eq_mul_inv,le_div_iff₀ (tower_pos _ _)]
    exact (mul_le_mul_of_nonneg_right
      ((by norm_num : (9:ℝ) ≤ 80000).trans (tower_big big 18001 (by decide)))
      (tower_pos _ _).le).trans (radix_product big (by decide) (by decide))
  have h : arcRadius t ≤ 1 := inv_le_one_of_one_le₀ (tower_one _ _)
  change _ ≤ tower t 18002*(arcRadius t/4)
  linarith only [y,h]

theorem arcRadius_small (big : 600001 ≤ t) :
    10*arcRadius t ≤ startRadius t := by
  rw [arcRadius,startRadius,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  exact (mul_le_mul_of_nonneg_right
    ((by norm_num : (10:ℝ) ≤ 80000).trans (tower_big big 18000 (by decide)))
    (tower_pos _ _).le).trans (radix_product big (by decide) (by decide))

theorem arcRadius_room (big : 600001 ≤ t) :
    8/(arcLength t:ℝ) ≤ arcRadius t ^2 := by
  rw [arcLength_cast,arcRadius,inv_pow,← one_div,div_le_div_iff₀ (tower_pos _ _)
    (pow_pos (tower_pos _ _) _),one_mul]
  refine (mul_le_mul ((by norm_num : (8:ℝ) ≤ 80000).trans
    (tower_big big 18002 (by decide)))
    (tower_raise big (by decide : 18001 < 18002) (by omega : 2 ≤ t))
    (sq_nonneg _) (tower_pos _ _).le).trans ?_
  exact radix_product big (by decide) (by decide)

theorem resonance_room (big : 600001 ≤ t) :
    8/(arcLength t:ℝ) ≤ (tower t 85889)⁻¹*(invPower t 31515/100) := by
  have a := (power_gain big (by decide : 31515 < 31516)
    (by norm_num : (800:ℝ) ≤ 600001)).trans
    (polynomial_le_tower big (by decide) 3 (by decide))
  have c := (mul_le_mul_of_nonneg_left a (tower_pos t 85889).le).trans
    (radix_product big (by decide : 85889 < 85890) (by decide))
  rw [arcLength_cast,invPower,← mul_div_assoc,← mul_inv,← one_div,div_div,
    div_le_div_iff₀ (tower_pos _ _) (mul_pos (mul_pos (tower_pos _ _) (power_pos big _))
      (by norm_num : (0:ℝ) < 100))]
  linarith only [c]

end Sketch
end BGT.Gap.Power.Rotations
