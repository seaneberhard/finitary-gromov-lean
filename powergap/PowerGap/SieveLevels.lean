/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.EarlyBounds

/-! The minor size may be chosen independently in the original space and on the projected vectors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1200000
variable {t d e n j i k m l r M L H a z : ℕ}

theorem arcThreshold_gap_at (hi : i ≤ 30000) (big : 600001 ≤ t) (lo : 236997 ≤ e) :
    arcThreshold t e ^2 ≤ invPower t i ^2/4 := by
  rw [arcThreshold,sq,sq,invPower_mul,invPower_mul,le_div_iff₀ (by norm_num : (0:ℝ)<4),
    mul_comm]
  exact invPower_gain big (by omega) (by norm_num)

theorem arcThreshold_few_at (small : 150550 ≤ a) (big : 600001 ≤ t) (lo : 236997 ≤ e)
    (dim : d ≤ t^(e+1)) :
    3000*((d:ℝ)*arcThreshold t e ^2) ≤ ((t^a:ℕ):ℝ) := by
  have h : (d:ℝ) ≤ power t (e+1) := by unfold power; exact_mod_cast dim
  change _ ≤ power t a
  rw [arcThreshold,sq,invPower_mul,← mul_assoc,invPower,← div_eq_mul_inv,
    div_le_iff₀ (power_pos big _),power_mul]
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans
    (power_gain big (by omega) (by norm_num))

theorem arcThreshold_space_at (large : a ≤ 151200) (big : 600001 ≤ t) (lo : 236997 ≤ e)
    (rank : t^e ≤ d) : 1024*t^a ≤ d := by
  calc
    _ ≤ t*t^a := Nat.mul_le_mul_right _ (by omega)
    _ = t^(a+1) := (pow_succ' _ _).symm
    _ ≤ t^e := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := rank

theorem resonance_room_at (small : i ≤ 30000) (big : 600001 ≤ t) :
    8/(arcLength t:ℝ) ≤ (tower t 85889)⁻¹*(invPower t i/100) := by
  have a := (power_gain big (by omega : i < 30001)
    (by norm_num : (800:ℝ) ≤ 600001)).trans
    (polynomial_le_tower big (by decide) 3 (by decide))
  have c := (mul_le_mul_of_nonneg_left a (tower_pos t 85889).le).trans
    (radix_product big (by decide : 85889 < 85890) (by decide))
  rw [arcLength_cast,invPower,← mul_div_assoc,← mul_inv,← one_div,div_div,
    div_le_div_iff₀ (tower_pos _ _) (mul_pos (mul_pos (tower_pos _ _) (power_pos big _))
      (by norm_num : (0:ℝ) < 100))]
  linarith only [c]

theorem resonance_exponent_at (big : 600001 ≤ t) (size : 1024 ≤ d) (cap : j+5 ≤ 85889+a) :
    t^3*(d*t^j) ≤ t^85889*(d/1024*t^a) := by
  have b : d ≤ d/1024*t :=
    (show d ≤ d/1024*2048 by omega).trans (Nat.mul_le_mul_left _ (by omega))
  rw [mul_left_comm,← pow_add,mul_left_comm (t^85889),← pow_add]
  refine (Nat.mul_le_mul_right _ b).trans ?_
  rw [mul_assoc,← pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem resonance_decay_at (big : 600001 ≤ t) (size : 1024 ≤ d) (cap : j+5 ≤ 85889+a)
    (ip : i ≤ 300000) :
    (tower t 85889)⁻¹^(d/1024*t^a) ≤ invPower t i^(d*t^j) := by
  rw [invPower,inv_pow,inv_pow]
  apply (inv_le_inv₀ (pow_pos (tower_pos _ _) _) (pow_pos (power_pos big _) _)).mpr
  refine (pow_le_pow_left₀ (power_pos big _).le
    (polynomial_le_tower big (by omega) 3 (by decide)) _).trans ?_
  rw [tower,tower,← pow_mul,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (resonance_exponent_at big size cap)

end Sketch
end BGT.Gap.Power.Rotations
