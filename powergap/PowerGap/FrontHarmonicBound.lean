/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontScalarAngle

/-! Removal of the scalar part on a compressed harmonic matrix. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}


open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M H Z O : E →L[ℝ] E} {ε g τ α : ℝ}


theorem scalar_small (a : Scaled M) (small : 4*finrank ℝ P ≤ finrank ℝ E)
    (kill : ⟪vec M,vec W⟫ = 0) (w : ‖vec W‖ ≤ 1)
    (image : ∀ x, Z x ∈ C) (dim : √(finrank ℝ C:ℝ) ≤ α*√(finrank ℝ E:ℝ))
    (fit : ‖vec (W-Pᗮ.starProjection*M-Z)‖ ≤ α) (tiny : α ≤ 1/8) :
    ‖vec M‖ ≤ 8*α := by
  have p := (norm_nonneg _).trans fit
  have u := remaining_angle a small
  have v := relative_rows a image dim p
  have n := norm_inner_le_norm (𝕜:=ℝ) (vec (W-Pᗮ.starProjection*M-Z)) (vec M)
  rw [Real.norm_eq_abs] at n
  have lower := (neg_le_abs _).trans
    (n.trans (mul_le_mul_of_nonneg_right fit (norm_nonneg _)))
  rw [vec_sub,vec_sub,inner_sub_left,inner_sub_left,real_inner_comm (vec M) (vec W),kill] at lower
  have t : ‖vec M‖^2 ≤ 2*(α*‖vec M‖ + ‖vec Z‖*(α*‖vec M‖)) := by
    linarith only [lower,u,(neg_le_abs _).trans v]
  have bound : ‖vec Z‖ ≤ 2+‖vec M‖ := by
    rw [vec_sub,vec_sub,norm_sub_rev] at fit
    have h := norm_sub_norm_le (vec Z) (vec W-vec (Pᗮ.starProjection*M))
    linarith only [h,fit,w,tiny,norm_sub_le (vec W) (vec (Pᗮ.starProjection*M)),left_hs Pᗮ M]
  by_cases z : ‖vec M‖ = 0
  · rw [z]; positivity
  have tv : ‖vec M‖ ≤ 2*(α+‖vec Z‖*α) := by
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm z))
    linarith only [t]
  linarith only [tv,mul_le_mul_of_nonneg_right bound p,
    mul_le_mul_of_nonneg_left tiny (norm_nonneg (vec M))]


end Front
end BGT.Gap.Power.Rotations
