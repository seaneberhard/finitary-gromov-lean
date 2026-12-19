/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SieveResolution

/-! Convert the exponential suppression to the scale required by each of the two spherical codes. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1200000
variable {t d e n j i k m l r M L H a : ℕ}

theorem resonance_exponent (big : 600001 ≤ t) (size : 1024 ≤ d) (cap : j ≤ 235200) :
    t^3*(d*t^j) ≤ t^87100*(d/1024*t^154200) := by
  have b : d ≤ d/1024*t :=
    (show d ≤ d/1024*2048 by omega).trans (Nat.mul_le_mul_left _ (by omega))
  rw [mul_left_comm,← pow_add,mul_left_comm (t^87100),← pow_add]
  refine (Nat.mul_le_mul_right _ b).trans ?_
  rw [mul_assoc,← pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem resonance_decay (big : 600001 ≤ t) (size : 1024 ≤ d) (cap : j ≤ 235200)
    (ip : i ≤ 300000) :
    (tower t 87100)⁻¹^(d/1024*t^154200) ≤ invPower t i^(d*t^j) := by
  rw [invPower,inv_pow,inv_pow]
  apply (inv_le_inv₀ (pow_pos (tower_pos _ _) _) (pow_pos (power_pos big _) _)).mpr
  refine (pow_le_pow_left₀ (power_pos big _).le
    (polynomial_le_tower big (by omega) 3 (by decide)) _).trans ?_
  rw [tower,tower,← pow_mul,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (resonance_exponent big size cap)

end Sketch
end BGT.Gap.Power.Rotations
