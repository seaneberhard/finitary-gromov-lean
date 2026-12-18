/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.QuarticScale

/-! Pay the ratio of nominal to actual dimension once in each term of the sample variance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {c d n θ a b u v w y z : ℝ}

theorem overlap_scale (p : 0 < d) (dim : d ≤ n) :
    n * v^2 ≤ d * (v * samplingScale n d)^2 := by
  have s := samplingScale_one p dim
  have a : d * samplingScale n d = n := by rw [samplingScale,mul_div_cancel₀ _ p.ne']
  have t : n ≤ d * samplingScale n d ^ 2 :=
    a.ge.trans (mul_le_mul_of_nonneg_left (by rw [sq]; exact le_mul_of_one_le_left (zero_le_one.trans s) s) p.le)
  rw [mul_pow,mul_left_comm d,mul_comm n]
  exact mul_le_mul_of_nonneg_left t (sq_nonneg _)

theorem overlap_scale_small (p : 1 ≤ c) (h : 2*θ ≤ w^2) :
    2*(θ*c) ≤ (w*c)^2 := by
  rw [← mul_assoc,mul_pow]
  exact mul_le_mul h (by rw [sq]; exact le_mul_of_one_le_left (zero_le_one.trans p) p)
    (zero_le_one.trans p) (sq_nonneg _)

theorem scale_terms (p : 1 ≤ c) (u₀ : 0 ≤ u) (y₀ : 0 ≤ y) (z₀ : 0 ≤ z)
    (h : 2*(a*(200000010*θ)+u*(1+w*b+v)+y+z) ≤ d) :
    2*(a*(200000010*(θ*c))+u*(1+(w*c)*b+v*c)+y+z) ≤ d*c := by
  linarith only [mul_le_mul_of_nonneg_right h (zero_le_one.trans p),
    le_mul_of_one_le_right u₀ p,le_mul_of_one_le_right y₀ p,le_mul_of_one_le_right z₀ p]

end Sketch
end BGT.Gap.Power.Rotations
