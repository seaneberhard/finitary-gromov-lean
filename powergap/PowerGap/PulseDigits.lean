/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PulseArithmetic

/-! The digit argument at relative precision equal to the square root of the displacement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {B d h H δ ζ k : ℝ}

theorem pulse_digit_room (a : 0 < ζ) (l : ζ^3 ≤ h) (u : h ≤ H)
    (p : H ≤ 1) (g : 2*δ ≤ ζ^6) (m : (4*k^2)^2 * H ≤ 1) :
    δ+2*(k*h)^2 ≤ √h*h := by
  have hp := (show 0 < ζ^3 by positivity).trans_le l
  have j : 2*δ ≤ √h*h := calc
    _ ≤ (ζ^3)^2 := g.trans_eq (by ring)
    _ ≤ h^2 := pow_le_pow_left₀ (by positivity) l 2
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (le_sqrt_self_iff.mpr (u.trans p)) hp.le
  have t : 4*k^2 * √h ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,Real.sq_sqrt hp.le,one_pow]
    exact (mul_le_mul_of_nonneg_left u (sq_nonneg _)).trans m
  have v := mul_le_mul_of_nonneg_right t (show 0 ≤ √h*h by positivity)
  rw [mul_assoc (4*k^2),← mul_assoc (√h),← sq,Real.sq_sqrt hp.le] at v
  linarith only [j,v]

theorem pulse_digit_max (a : 0 < h) (u : h ≤ 1) (dp : 0 ≤ d) (b : 16*d^2 < B^5) :
    (√d*(2*√h)*h)^4 < B^5*h^5 := by
  calc
    _ = 16*d^2*h*h^5 := by
      rw [mul_pow,mul_pow,mul_pow,show 4=2*2 by decide,pow_mul (√d),pow_mul (√h),
        Real.sq_sqrt dp,Real.sq_sqrt a.le]
      ring
    _ < _ := mul_lt_mul_of_pos_right
      (lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) u) b) (by positivity)

end Sketch
end BGT.Gap.Power.Rotations
