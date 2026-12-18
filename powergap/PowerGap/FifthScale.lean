/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScaledOverlap

/-! Use a single factor of the dimension ratio for all five terms in the variance estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {c d n θ a b u v w y z : ℝ}

theorem fifth_scale (p : 0 < d) (dim : d ≤ n) (tp : 0 ≤ θ) :
    n^4*θ^5 ≤ d^4*(θ*samplingScale n d)^5 := by
  have a := samplingScale_one p dim
  have b := pow_le_pow_right₀ a (by decide : 4 ≤ 5)
  have e : d^4*(samplingScale n d)^4 = n^4 := by
    rw [samplingScale,← mul_pow,mul_div_cancel₀ _ p.ne']
  rw [← e,mul_pow θ,mul_right_comm (d^4),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) (by positivity)

theorem fifth_identity (p : 0 < d) (dim : d ≤ n) :
    n^4 ≤ d^4*(samplingScale n d)^5 := by
  simpa only [one_pow,mul_one,one_mul] using fifth_scale (θ := 1) p dim zero_le_one

theorem fifth_terms (p : 1 ≤ c) (u₀ : 0 ≤ u) (y₀ : 0 ≤ y) (z₀ : 0 ≤ z) (v₀ : 0 ≤ v)
    (h : 2*(a*(10^20*(2*θ)+100*θ)+u*(10^20*(1+w*b)+100)+y+z+v) ≤ d) :
    2*(a*(10^20*(2*(θ*c))+100*(θ*c))+u*(10^20*(1+(w*c)*b)+100*c)+y+z+v) ≤ d*c := by
  linarith only [mul_le_mul_of_nonneg_right h (zero_le_one.trans p),
    le_mul_of_one_le_right u₀ p,le_mul_of_one_le_right y₀ p,le_mul_of_one_le_right z₀ p,
    le_mul_of_one_le_right v₀ p]

end Sketch
end BGT.Gap.Power.Rotations
