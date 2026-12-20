/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscReturnHalfPlane

/-! A pointwise majorant with only a linear dependence on the global height. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

variable {H C : ℝ}

theorem small_tail (p : 0 ≤ H) (wide : 10000*H ≤ (2:ℝ)^h)
    (a : ‖z‖ ≤ 1/36) (b : ‖w‖ ≤ 1/2) :
    z.re^2 ≤ 1/1000 + H*(z*w^h).re := by
  have c : ‖z*w^h‖ ≤ (1/2:ℝ)^h := by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (a.trans (by norm_num))).trans
      (pow_le_pow_left₀ (norm_nonneg _) b _)
  have r : H*(1/2:ℝ)^h ≤ 1/10000 := by
    rw [one_div,inv_pow,← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [wide]
  have d := mul_le_mul_of_nonneg_left (abs_le.mp ((Complex.abs_re_le_norm _).trans c)).1 p
  have y := pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans a) 2
  rw [sq_abs] at y
  linarith only [d,y,r]

theorem return_pay (cap : ‖z‖ ≤ H) (wide : 10000*H ≤ (2:ℝ)^h)
    (p : 0 ≤ ε) (tiny : (2*H+1)*ε ≤ 1) (acc : ε ≤ 1/4)
    (b : ‖w‖ ≤ 1) (e : ‖w*(1+z)-z‖ ≤ ε)
    (q : 0 ≤ C) (good : C ≤ 1 → ‖z‖ ≤ 1/36) :
    z.re^2 ≤ 1/1000 + H*(z*w^h).re + H*(2*h+2)*C := by
  have u := (norm_nonneg _).trans cap
  rcases le_total C 1 with l|l
  · exact (small_tail u wide (good l) (jump_small (good l) b (e.trans acc))).trans
      (le_add_of_nonneg_right (by positivity))
  have a := real_half cap p tiny b e
  have y := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (jump_diff b
    (e.trans (acc.trans (by norm_num))) h))
  rw [Complex.sub_re] at y
  have t : |z.re| ≤ (z*w^h).re+(2*h+2)*C := by
    have v := le_mul_of_one_le_right (show 0 ≤ 2*(h:ℝ)+2 by positivity) l
    exact abs_le.mpr ⟨by linarith only [a,y,v],by linarith only [y,v]⟩
  have z₁ := mul_le_mul ((Complex.abs_re_le_norm z).trans cap) t (abs_nonneg _) u
  rw [← sq,sq_abs] at z₁
  linarith only [z₁]
end Disc

end Sketch
end BGT.Gap.Power.Rotations
