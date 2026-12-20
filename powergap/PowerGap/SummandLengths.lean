/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandControl

/-! Length arithmetic on words in translated conjugators. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Summand

set_option exponentiation.threshold 4000000
variable {t e i l d q k a b c r j u h : ℕ} {x y z : ℝ}


def horizon (t : ℕ) : ℕ := 2^(t^122760)

theorem length (big : 600001 ≤ t) :
    (2^(t^120000))*(2^(t^122680))*(2^(t^122660))*(2*2^(t^122700)) ≤ horizon t := by
  have x := radix_product big (by decide : 120000 < 122681) (by decide : 122680 < 122681)
  have y := tower_times big x (le_refl (tower t 122660)) (by decide : 122681 < 122682)
    (by decide) (tower_pos _ _).le
  have z := tower_times big (tower_up big 3 (by decide) (by norm_num : (2:ℝ) ≤ 80000))
    (le_refl (tower t 122700)) (by decide : 3 < 122701) (by decide) (tower_pos _ _).le
  have w := tower_times big y z (by decide : 122682 < 122760) (by decide)
    (mul_nonneg (by norm_num) (tower_pos _ _).le)
  unfold tower at w
  unfold horizon
  exact_mod_cast w

theorem depth (big : 600001 ≤ t) :
    2^(t^120000)*4*2 ≤ horizon t := by
  have one : 1 ≤ 2^(t^122660) := one_le_pow₀ (by decide)
  have four : 4 ≤ 2^(t^122680) := by
    apply le_trans (by decide : 4 ≤ 2^(2:ℕ))
    exact Nat.pow_le_pow_right (by decide) ((by omega : 2 ≤ t).trans
      (Nat.le_self_pow (by decide) _))
  have two : 2 ≤ 2*2^(t^122700) := Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
  exact (Nat.mul_le_mul ((Nat.mul_le_mul_left _ four).trans
    (Nat.le_mul_of_pos_right _ one)) two).trans (length big)

theorem grow (big : 600001 ≤ t) (x : j ≤ 2^(t^122660)) :
    j+4+j ≤ 2^(t^122680) := by
  have u := tower_times big (tower_up big 3 (by decide) (by norm_num : (6:ℝ) ≤ 80000))
    (le_refl (tower t 122660)) (by decide : 3 < 122680) (by decide) (tower_pos _ _).le
  have v : 6*2^(t^122660) ≤ 2^(t^122680) := by unfold tower at u;exact_mod_cast u
  have h : 0 < (2:ℕ)^(t^122660) := pow_pos (by decide) _
  omega

theorem horizon_le (big : 600001 ≤ t) : horizon t ≤ arcLength t := by
  unfold horizon arcLength
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (by decide))

end Summand

end Sketch
end BGT.Gap.Power.Rotations
