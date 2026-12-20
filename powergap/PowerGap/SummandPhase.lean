/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RealPhases

/-! Nearby cosines give nearby phases on the upper semicircle, including at the endpoints. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

namespace Spectrum
variable {s t w : ℝ}

theorem root_delta (a : 0 ≤ s) (b : 0 ≤ t) :
    (√s-√t)^2 ≤ |s-t| := by
  rcases le_total s t with q|q
  · rw [abs_of_nonpos (sub_nonpos.mpr q)]
    nlinarith only [Real.sq_sqrt a,Real.sq_sqrt b,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt q) (Real.sqrt_nonneg s)]
  rw [abs_of_nonneg (sub_nonneg.mpr q)]
  nlinarith only [Real.sq_sqrt a,Real.sq_sqrt b,
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt q) (Real.sqrt_nonneg t)]

theorem phase_distance (a : |s| ≤ 1) (b : |t| ≤ 1) :
    ‖phase s - phase t‖^2 ≤ 4*|s-t| := by
  have asq : s^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) a 2
  have bsq : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) b 2
  have r := root_delta (sub_nonneg.mpr asq) (sub_nonneg.mpr bsq)
  rw [sub_sub_sub_cancel_left,sq_sub_sq t s] at r
  have h : |t+s| ≤ 2 := (abs_add_le _ _).trans ((add_le_add b a).trans_eq (by norm_num))
  have f : |s-t| ≤ 2 := (abs_sub _ _).trans ((add_le_add a b).trans_eq (by norm_num))
  rw [abs_mul,abs_sub_comm t s] at r
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  change (s-t)*(s-t) + (√(1-s^2)-√(1-t^2))*(√(1-s^2)-√(1-t^2)) ≤ _
  nlinarith only [r,sq_abs (s-t),mul_le_mul_of_nonneg_right f (abs_nonneg (s-t)),
    mul_le_mul_of_nonneg_right h (abs_nonneg (s-t))]

theorem phase_close (a : |s| ≤ 1) (b : |t| ≤ 1)
    (cost : 16*(k:ℝ)^2*w ≤ 1) (near : |s-t| ≤ w) :
    (k:ℝ)*‖phase s-phase t‖ ≤ 1/2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_left ((phase_distance a b).trans
    (mul_le_mul_of_nonneg_left near (by norm_num))) (sq_nonneg (k:ℝ)),cost]

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations
