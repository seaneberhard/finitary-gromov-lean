/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProjectionRetention

/-! Control the quadratic test of the mean by its scalar part. The exceptional row estimate is applied after right multiplication. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P Q : Submodule ℝ E} {X Y M Z : E →L[ℝ] E} {δ ρ ε θ : ℝ}
  {V : Rot E} {A : Finset (Rot E)} {law : Law E}

theorem tilt_unit (X : E →L[ℝ] E) (p : ‖X‖ ≤ 1) :
    ‖vec X‖^2 ≤ (finrank ℝ E:ℝ) := by
  refine (vec_bound X).trans (mul_le_of_le_one_right (by positivity) ?_)
  exact pow_le_one₀ (norm_nonneg _) p

theorem tilt_mixed (p : ‖X‖ ≤ 1) (m : ‖M‖ ≤ 2)
    (cut : ‖Qᗮ.starProjection*M‖ ≤ δ) (w : ℝ)
    (fit : (8*(finrank ℝ Q:ℝ)+2*finrank ℝ E*δ^2)*w^2 ≤ finrank ℝ E) :
    |⟪vec X,vec (M*X)⟫*w| ≤ (finrank ℝ E:ℝ) := by
  have a : ‖M*X‖ ≤ 2 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) p).trans m)
  have b : ‖Qᗮ.starProjection*(M*X)‖ ≤ δ := by
    rw [← mul_assoc]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) p).trans cut)
  have z : ‖vec (M*X)‖^2*w^2 ≤ (finrank ℝ E:ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_right ((project_sq Q _).trans
      (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) a 2) (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) b 2) (by positivity))))
      (sq_nonneg w)) ?_
    linarith only [fit]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) (vec X) (vec (M*X))) 2
  rw [Real.norm_eq_abs,sq_abs,mul_pow] at h
  refine (mul_le_mul_of_nonneg_right h (sq_nonneg w)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul (tilt_unit X p) z (by positivity) (by positivity)).trans_eq (sq _).symm

end Sketch
end BGT.Gap.Power.Rotations
