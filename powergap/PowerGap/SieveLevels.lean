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

set_option exponentiation.threshold 25000000
variable {t d e n j i k m l r M L H a z : ℕ}

theorem arcThreshold_few_at (small : ((Rotations.splitAt e)+20) ≤ a) (big : 6000001 ≤ t) (_lo : 1899995 ≤ e)
    (dim : d ≤ t^(e+1)) :
    3000*((d:ℝ)*arcThreshold t e ^2) ≤ ((t^a:ℕ):ℝ) := by
  have h : (d:ℝ) ≤ power t (e+1) := by unfold power; exact_mod_cast dim
  change _ ≤ power t a
  rw [arcThreshold,sq,invPower_mul,← mul_assoc,invPower,← div_eq_mul_inv,
    div_le_iff₀ (power_pos big _),power_mul]
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans
    (power_gain big (by omega) (by norm_num))

theorem resonance_exponent_at (big : 6000001 ≤ t) (size : 1024 ≤ d) (cap : j+5 ≤ 1164360+a) :
    t^3*(d*t^j) ≤ t^1164360*(d/1024*t^a) := by
  have b : d ≤ d/1024*t :=
    (show d ≤ d/1024*2048 by omega).trans (Nat.mul_le_mul_left _ (by omega))
  rw [mul_left_comm,← pow_add,mul_left_comm (t^1164360),← pow_add]
  refine (Nat.mul_le_mul_right _ b).trans ?_
  rw [mul_assoc,← pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem resonance_decay_at (big : 6000001 ≤ t) (size : 1024 ≤ d) (cap : j+5 ≤ 1164360+a)
    (ip : i ≤ 3000001) :
    (tower t 1164360)⁻¹^(d/1024*t^a) ≤ invPower t i^(d*t^j) := by
  rw [invPower,inv_pow,inv_pow]
  apply (inv_le_inv₀ (pow_pos (tower_pos _ _) _) (pow_pos (power_pos big _) _)).mpr
  refine (pow_le_pow_left₀ (power_pos big _).le
    (polynomial_le_tower big (by omega) 3 (by decide)) _).trans ?_
  rw [tower,tower,← pow_mul,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (resonance_exponent_at big size cap)

end Sketch
end BGT.Gap.Power.Rotations
