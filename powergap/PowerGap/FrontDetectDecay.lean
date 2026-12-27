/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontDetectCard

/-! Comparing the exponential gain and the inverse-power target in the order filter. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


open Sketch.Spectrum

theorem detect_decay (big : 6000001 ≤ t) (span : 3+j ≤ l+k)
    (cap : n ≤ 10000000) (d : ℕ) :
    (tower t l)⁻¹^(d*t^k) ≤ invPower t n^(d*t^j) := by
  rw [invPower,inv_pow,inv_pow]
  apply (inv_le_inv₀ (pow_pos (tower_pos _ _) _) (pow_pos (power_pos big _) _)).mpr
  refine (pow_le_pow_left₀ (power_pos big _).le
    (polynomial_le_tower big cap 3 (by decide)) _).trans ?_
  rw [tower,tower,← pow_mul,← pow_mul]
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  rw [mul_left_comm,← pow_add,mul_left_comm (t^l),← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) span)

end Front
end BGT.Gap.Power.Rotations
