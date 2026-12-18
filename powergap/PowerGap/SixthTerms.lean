/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IncidentTerms

/-! The rescaling by the dimension ratio in the six-term estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {c d θ a u v y z z' : ℝ}

theorem sixth_terms (p : 1 ≤ c) (u₀ : 0 ≤ u) (z₀ : 0 ≤ z) (z'₀ : 0 ≤ z') (v₀ : 0 ≤ v)
    (h : 2*(a*(10^20*(2*θ)+100*θ)+u*(10^20*(10^20*1+100)+100)+y+z+z'+v) ≤ d) :
    2*(a*(10^20*(2*(θ*c))+100*(θ*c))+u*(10^20*(10^20*1+100*c)+100*c)+y*c+z+z'+v) ≤ d*c := by
  linarith only [mul_le_mul_of_nonneg_right h (zero_le_one.trans p),
    le_mul_of_one_le_right u₀ p,le_mul_of_one_le_right z₀ p,le_mul_of_one_le_right z'₀ p,
    le_mul_of_one_le_right v₀ p]

variable {n : ℝ}

theorem seventh_scale (p : 0 < d) (dim : d ≤ n) (tp : 0 ≤ θ) :
    n^6*θ^7 ≤ d^6*(θ*samplingScale n d)^7 := by
  have a := samplingScale_one p dim
  have b := pow_le_pow_right₀ a (by decide : 6 ≤ 7)
  have e : d^6*(samplingScale n d)^6 = n^6 := by
    rw [samplingScale,← mul_pow,mul_div_cancel₀ _ p.ne']
  rw [← e,mul_pow θ,mul_right_comm (d^6),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) (by positivity)

end Sketch
end BGT.Gap.Power.Rotations
