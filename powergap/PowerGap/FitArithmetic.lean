/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LongPurity

/-! Arithmetic of the projected purity estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

theorem fit_arithmetic {x y z l d r : ℝ}
    (mass : d^2*x^2 ≤ (30*10^9)*d+1800*(l*r)^2)
    (q : 0 ≤ y) (p : 0 ≤ d) (lp : 2 ≤ l)
    (v : l*y ≤ l*z+(21/20)*x) (u : 0 ≤ z) (w : √d*z ≤ 6000) :
    d^2*y^2 ≤ (42*10^9)*d+4000*r^2 := by
  have h : 0 < l := by linarith only [lp]
  have a : (l*y)^2 ≤ 2*(l*z)^2+(441/200)*x^2 := by
    nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ l*y) v 2,
      sq_nonneg (l*z-(21/20)*x)]
  have b := pow_le_pow_left₀ (by positivity) w 2
  rw [mul_pow,Real.sq_sqrt p] at b
  have b₁ := mul_le_mul_of_nonneg_left b (show 0 ≤ d*l^2 by positivity)
  have b₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) lp 2) p
  have b₃ : 0 ≤ (l*r)^2 := sq_nonneg _
  apply le_of_mul_le_mul_left _ (show 0 < l^2 by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left a (sq_nonneg d),mass,b₁,b₂,b₃,p]

end Sketch
end BGT.Gap.Power.Rotations
