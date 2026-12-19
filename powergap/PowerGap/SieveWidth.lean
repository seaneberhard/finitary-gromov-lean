/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SieveLevels

/-! The cost of resolving large scalar pairs depends on the precision needed in the given block. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1200000
variable {t d e n j i k m l r M L H a z : ℕ}

def sieveWidth (t z : ℕ) := (tower t (z+1))⁻¹

theorem sieveWidth_fit (big : 600001 ≤ t) (low : 3 ≤ z) :
    2+sieveWidth t z/4 ≤ 2^(t^(z+2))*(sieveWidth t z/4) := by
  have y : (9:ℝ) ≤ tower t (z+2)*sieveWidth t z := by
    rw [sieveWidth,← div_eq_mul_inv,le_div_iff₀ (tower_pos _ _)]
    exact (mul_le_mul_of_nonneg_right
      ((by norm_num : (9:ℝ) ≤ 80000).trans (tower_big big (z+1) (by omega)))
      (tower_pos _ _).le).trans (radix_product big (by omega) (by omega))
  have h : sieveWidth t z ≤ 1 := inv_le_one_of_one_le₀ (tower_one _ _)
  change _ ≤ tower t (z+2)*(sieveWidth t z/4)
  linarith only [y,h]

theorem sieveWidth_small (big : 600001 ≤ t) (low : 3 ≤ z) :
    10*sieveWidth t z ≤ (tower t z)⁻¹ := by
  rw [sieveWidth,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  exact (mul_le_mul_of_nonneg_right
    ((by norm_num : (10:ℝ) ≤ 80000).trans (tower_big big z (by omega)))
    (tower_pos _ _).le).trans (radix_product big (by omega) (by omega))

theorem sieveWidth_room (big : 600001 ≤ t) (low : 3 ≤ z) (top : z ≤ 69460) :
    8/(arcLength t:ℝ) ≤ sieveWidth t z ^2 := by
  rw [arcLength_cast,sieveWidth,inv_pow,← one_div,div_le_div_iff₀ (tower_pos _ _)
    (pow_pos (tower_pos _ _) _),one_mul]
  refine (mul_le_mul ((by norm_num : (8:ℝ) ≤ 80000).trans
    (tower_big big (z+2) (by omega)))
    (tower_raise big (by omega : (z+1) < (z+2)) (by omega : 2 ≤ t))
    (sq_nonneg _) (tower_pos _ _).le).trans ?_
  exact radix_product big (by omega) (by omega)

theorem sieveWidth_price (big : 600001 ≤ t) (dp : 0 < d) :
    t^(z+2)*2+2*t^(z+2)*(t^160970*d) ≤ d*t^(z+2+160970+1) := by
  have tp : 0 < t := by omega
  have u : t^(z+2) ≤ d*t^(z+2+160970) := (Nat.pow_le_pow_right tp (by omega : (z+2) ≤ (z+2+160970))).trans
    (Nat.le_mul_of_pos_left _ dp)
  have a : 2*t^(z+2)*(t^160970*d) = 2*(d*t^(z+2+160970)) := by
    rw [pow_add t (z+2) 160970]
    ring
  rw [a,pow_succ' t (z+2+160970),mul_left_comm d]
  exact (show t^(z+2)*2+2*(d*t^(z+2+160970)) ≤ 4*(d*t^(z+2+160970)) by omega).trans
    (Nat.mul_le_mul_right _ (by omega))

theorem sieveWidth_total (big : 600001 ≤ t) (dp : 0 < d) (room : (z+2+160970+1) ≤ j+4) :
    2^(d*t^(j+4))*2^(t^(z+2)*2+2*t^(z+2)*(t^160970*d)) ≤ 2^(d*t^(j+5)) := by
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h := (sieveWidth_price (z := z) big dp).trans (Nat.mul_le_mul_left d
    (Nat.pow_le_pow_right (by omega : 0 < t) room))
  rw [show j+5 = j+4+1 by omega,pow_succ' t (j+4),mul_left_comm d t]
  exact (show _ ≤ 2*(d*t^(j+4)) from (Nat.add_le_add le_rfl h).trans_eq
    (two_mul _).symm).trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ t))

end Sketch
end BGT.Gap.Power.Rotations
