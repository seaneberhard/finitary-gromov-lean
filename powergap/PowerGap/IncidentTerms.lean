/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TripleTerms

/-! The second sampling term still needs only one factor of the dimension ratio. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {c d θ a u v y z : ℝ}

theorem incident_terms (p : 1 ≤ c) (u₀ : 0 ≤ u) (z₀ : 0 ≤ z) (v₀ : 0 ≤ v)
    (h : 2*(a*(10^20*(2*θ)+100*θ)+u*(10^20*(10^20*1+100)+100)+y+z+v) ≤ d) :
    2*(a*(10^20*(2*(θ*c))+100*(θ*c))+u*(10^20*(10^20*1+100*c)+100*c)+y*c+z+v) ≤ d*c := by
  linarith only [mul_le_mul_of_nonneg_right h (zero_le_one.trans p),
    le_mul_of_one_le_right u₀ p,le_mul_of_one_le_right z₀ p,
    le_mul_of_one_le_right v₀ p]

theorem incident_scale {j : ℝ} (p : 1 ≤ c) (h : 16*j^5 ≤ θ^4) (tp : 0 < θ) :
    j^5*(2*(θ⁻¹*c))^4 ≤ c^5 := by
  have r : 16*j^5*(θ⁻¹)^4 ≤ 1 := by
    rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (pow_pos tp 4),one_mul]
    exact h
  calc
    _ = 16*j^5*(θ⁻¹)^4*c^4 := by ring
    _ ≤ c^4 := mul_le_of_le_one_left (by positivity) r
    _ ≤ c^5 := pow_le_pow_right₀ p (by decide)

end Sketch
end BGT.Gap.Power.Rotations
