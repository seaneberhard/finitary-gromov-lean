/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SixthTerms

/-! Move the common dimension multiplier outside the three leading error estimates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {c d θ a u v y z z' z'' : ℝ}

theorem seventh_terms (p : 1 ≤ c) (u₀ : 0 ≤ u) (z'₀ : 0 ≤ z') (z''₀ : 0 ≤ z'') (v₀ : 0 ≤ v)
    (h : 2*(a*(10^20*(2*θ)+100*θ)+u*(10^20*(10^20*1+100)+100)+y+z+z'+z''+v) ≤ d) :
    2*(a*(10^20*(2*(θ*c))+100*(θ*c))+u*(10^20*(10^20*1+100*c)+100*c)+y*c+z*c+z'+z''+v) ≤ d*c := by
  linarith only [mul_le_mul_of_nonneg_right h (zero_le_one.trans p),
    le_mul_of_one_le_right u₀ p,le_mul_of_one_le_right z''₀ p,le_mul_of_one_le_right z'₀ p,
    le_mul_of_one_le_right v₀ p]

end Sketch
end BGT.Gap.Power.Rotations
