/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SamplingScale

/-! Uniform fourth-power bound after allowing the ratio of the dimension cap to the actual dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {n d θ : ℝ}

theorem quartic_scale (p : 0 < d) (dim : d ≤ n) :
    n^3*θ^4 ≤ d^3*(θ*samplingScale n d)^4 := by
  have a := samplingScale_one p dim
  have b := pow_le_pow_right₀ a (by decide : 3 ≤ 4)
  have e : d^3*(samplingScale n d)^3 = n^3 := by
    rw [samplingScale,← mul_pow,mul_div_cancel₀ _ p.ne']
  rw [← e,mul_pow θ,mul_right_comm (d^3),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) (by positivity)

theorem quartic_inflate {c a b y z w : ℝ} (scale : 1 ≤ c) (bp : 0 ≤ b)
    (yp : 0 ≤ y) (zp : 0 ≤ z) (price : 2*(a*(200000010*θ)+b+y+z) ≤ w) :
    2*(a*(200000010*(θ*c))+b+y+z) ≤ w*c := by
  have g := mul_le_mul_of_nonneg_right price (zero_le_one.trans scale)
  linarith only [g,le_mul_of_one_le_right bp scale,le_mul_of_one_le_right yp scale,
    le_mul_of_one_le_right zp scale]

end Sketch
end BGT.Gap.Power.Rotations
