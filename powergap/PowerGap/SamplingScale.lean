/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LowOrders

/-! Use the same dimension in the purity estimate and in the squared error after rescaling. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {n d θ : ℝ}

def samplingScale (n d : ℝ) := n/d

theorem samplingScale_one (p : 0 < d) (dim : d ≤ n) : 1 ≤ samplingScale n d :=
  (one_le_div p).mpr dim

theorem samplingScale_identity (p : 0 < d) (n : ℝ) : d^2 * samplingScale n d = d*n := by
  rw [samplingScale,sq,mul_assoc,mul_div_cancel₀ _ p.ne']

theorem cubic_scale (p : 0 < d) (dim : d ≤ n) (tt : 0 ≤ θ) :
    n^2*θ^3 ≤ d^2*(θ*samplingScale n d)^3 := by
  have a := samplingScale_one p dim
  have b := pow_le_pow_right₀ a (by decide : 2 ≤ 3)
  have e : d^2*(samplingScale n d)^2 = n^2 := by
    rw [samplingScale,← mul_pow,mul_div_cancel₀ _ p.ne']
  rw [← e,mul_pow θ,mul_right_comm (d^2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) (by positivity)

theorem sample_inflate {c a b y w : ℝ} (scale : 1 ≤ c) (bp : 0 ≤ b)
    (yp : 0 ≤ y) (price : 2*(a*(7*θ)+b+y) ≤ w) :
    2*(a*(7*(θ*c))+b+y) ≤ w*c := by
  have g := mul_le_mul_of_nonneg_right price (zero_le_one.trans scale)
  linarith only [g,le_mul_of_one_le_right bp scale,le_mul_of_one_le_right yp scale]

theorem scale_cancel {x y : ℝ} (p : 0 < d)
    (bound : x ≤ y*samplingScale n d) : d^2*x ≤ d*n*y := by
  refine (mul_le_mul_of_nonneg_left bound (sq_nonneg _)).trans_eq ?_
  rw [← mul_assoc,mul_right_comm,samplingScale_identity p]

end Sketch
end BGT.Gap.Power.Rotations
