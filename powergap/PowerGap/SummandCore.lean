/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandParameters

/-! Two applications of the almost-invariant-vector argument at the longer scales. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Summand

set_option exponentiation.threshold 25000000
variable {t e i l d q k a b c r j u h : ℕ} {x y z : ℝ}

theorem core_room (big : 6000001 ≤ t) :
    8/((2^(t^1164300):ℕ):ℝ) ≤ ((tower t 1164270)⁻¹)^2 := by
  rw [tower_nat,inv_pow,← one_div,div_le_div_iff₀ (tower_pos _ _) (pow_pos (tower_pos _ _) 2),
    one_mul]
  exact (mul_le_mul ((by norm_num : (8:ℝ) ≤ 80000).trans (tower_big big 3 (by decide)))
    (tower_raise big (by decide : 1164270 < 1164271) (by omega)) (sq_nonneg _) (tower_pos _ _).le).trans
    (radix_product big (by decide) (by decide))

theorem core_walk (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    (d:ℝ) * (5*((2^(t^1164260):ℕ):ℝ)*(tower t 1164270)⁻¹)^2 ≤ 1 := by
  rw [tower_nat,← div_eq_mul_inv,div_pow,← mul_div_assoc,
    div_le_iff₀ (pow_pos (tower_pos _ _) _),one_mul]
  have a : 5*tower t 1164260 ≤ tower t 1164261 :=
    (mul_le_mul_of_nonneg_right ((by norm_num : (5:ℝ) ≤ 80000).trans (tower_big big 3 (by decide)))
      (tower_pos t 1164260).le).trans (radix_product big (by decide) (by decide))
  refine le_trans ?_ (le_self_pow₀ (tower_one t 1164270) (by decide : 2 ≠ 0))
  exact (mul_le_mul (cap big dim)
    ((pow_le_pow_left₀ (by have := tower_pos t 1164260; positivity) a 2).trans
      (tower_raise big (by decide : 1164261 < 1164262) (by omega))) (sq_nonneg _) (tower_pos _ _).le).trans
      (radix_product big (by decide) (by decide))

theorem core_many (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    4*(d:ℝ) < ((2^(t^1164260):ℕ):ℝ)*((tower t 1164240)⁻¹)^2 := by
  rw [tower_nat,inv_pow,← div_eq_mul_inv,lt_div_iff₀ (pow_pos (tower_pos _ _) _)]
  have a : 4*(d:ℝ) < tower t 4 := by
    have h := (mul_le_mul ((by norm_num : (8:ℝ) ≤ 80000).trans (tower_big big 3 (by decide)))
      (cap big dim) (Nat.cast_nonneg _) (tower_pos _ _).le).trans
      (radix_product big (by decide : 3 < 4) (by decide))
    linarith only [h,tower_pos t 4]
  exact (mul_lt_mul_of_pos_right a (pow_pos (tower_pos _ _) _)).trans_le
    ((mul_le_mul_of_nonneg_left (tower_raise big (by decide : 1164240 < 1164241) (by omega))
      (tower_pos t 4).le).trans (radix_product big (by decide) (by decide)))


end Summand

end Sketch
end BGT.Gap.Power.Rotations
