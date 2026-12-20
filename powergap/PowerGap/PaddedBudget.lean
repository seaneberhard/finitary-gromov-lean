/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RowMotion
public import PowerGap.TestCost

/-! A fixed recording exponent pays for all errors from the sign probes. Only the equivariance error of the original tensor still depends on the number of slots. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t d j m a b : ℕ}

theorem pad_cost (big : 6000001 ≤ t) (small : m ≤ t^3000001) (dim : d ≤ t^3000001) :
    (m:ℝ)*(d*(tower t 9)⁻¹) ≤ (tower t 6)⁻¹ := by
  rw [← mul_assoc,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),
    one_mul]
  have x := strong_dim big small 6 (by decide)
  have y := strong_dim big dim 6 (by decide)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul x y (by positivity) (tower_pos _ _).le)
    (tower_pos t 6).le).trans ?_
  rw [← sq,← pow_succ]
  exact tower_raise big (by decide) (by omega)

theorem pad_fit (big : 6000001 ≤ t) (ord : j ≤ t^3000001) :
    (j:ℝ)*(tower t 6)⁻¹ ≤ 1/2 := by
  rw [← div_eq_mul_inv,div_le_div_iff₀ (tower_pos _ _) (by norm_num),one_mul]
  refine (mul_le_mul (strong_dim big ord 4 (by decide))
    (le_trans (by norm_num : (2:ℝ) ≤ 80000) (tower_big big 4 (by decide)))
    (by norm_num) (tower_pos _ _).le).trans ?_
  rw [← sq]
  exact tower_raise big (by decide) (by omega)

theorem pad_test (big : 6000001 ≤ t) (lower : 6 ≤ a) (upper : a < b)
    {x y : ℝ} (eqv : x ≤ (tower t b)⁻¹) (p : 0 ≤ y) (size : y ≤ tower t a) :
    x*y ≤ (tower t 6)⁻¹ := by
  refine (mul_le_mul eqv size p (inv_nonneg.mpr (tower_pos _ _).le)).trans ?_
  rw [mul_comm,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  refine (mul_le_mul_of_nonneg_left (tower_mono big lower) (tower_pos t a).le).trans ?_
  rw [← sq]
  exact tower_raise big upper (by omega)

theorem pad_total (big : 6000001 ≤ t) (ord : j ≤ t^3000001)
    {x : ℝ} (test : x ≤ (tower t 6)⁻¹) :
    5*x+16*j*(tower t 6)⁻¹ ≤ (tower t 4)⁻¹ := by
  let w := tower t 4
  have k := strong_dim big ord 4 (by decide)
  have h : 80000 ≤ w := tower_big big 4 (by decide)
  refine (add_le_add (mul_le_mul_of_nonneg_left test (by norm_num : (0:ℝ) ≤ 5)) le_rfl).trans ?_
  rw [← add_mul,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  have v : 5+16*(j:ℝ) ≤ w^2 := by
    change (j:ℝ) ≤ w at k
    nlinarith only [k,h,sq_nonneg (w-20)]
  refine (mul_le_mul_of_nonneg_right v (tower_pos _ _).le).trans ?_
  change w^2*w ≤ _
  rw [← pow_succ]
  exact tower_raise big (by decide : 4 < 6) (by omega)

end Sketch
end BGT.Gap.Power.Rotations
