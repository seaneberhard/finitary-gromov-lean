/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPowerTrace

/-! Absorb the cubic remainder at polynomial resolution. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}


theorem turn_absorb (x : 1 ≤ a) (y : 0 ≤ b) (u : 0 ≤ ε)
    (h : 4*a^5*b ≤ 1)
    (z : b^2 ≤ (a^2+1)*(a*ε + a*b*a^2*(ε+b^2))) :
    b^2 ≤ 8*a^5*ε := by
  have l : 1 ≤ a^2 := one_le_pow₀ x
  have p := mul_le_mul_of_nonneg_right (show a^2+1 ≤ 2*a^2 by linarith)
    (show 0 ≤ a*ε + a*b*a^2*(ε+b^2) by positivity)
  have q := mul_le_mul_of_nonneg_right h (show 0 ≤ ε+b^2 by positivity)
  have r := mul_le_mul_of_nonneg_right
    (show a^3 ≤ a^5 from pow_le_pow_right₀ x (by decide)) u
  have s := mul_le_mul_of_nonneg_right (show 1 ≤ a^5 from one_le_pow₀ x) u
  linarith only [z,p,q,r,s,u]

end Front
end BGT.Gap.Power.Rotations
