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

theorem tilt_sharp (p : ‖X‖ ≤ 1) (m : ‖M‖ ≤ 2)
    (cut : ‖Qᗮ.starProjection*M‖ ≤ δ) {w : ℝ} (wp : 0 ≤ w)
    (fit : (2*(finrank ℝ Q:ℝ)+finrank ℝ E*δ)*w ≤ finrank ℝ E) :
    |⟪vec X,vec (M*X)⟫*w| ≤ (finrank ℝ E:ℝ) := by
  have a : ‖M*X‖ ≤ 2 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) p).trans m)
  have b : ‖Qᗮ.starProjection*(M*X)‖ ≤ δ := by
    rw [← mul_assoc]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) p).trans cut)
  have c := rows_test (P := Q) (Y := Q.starProjection*(M*X))
    (fun v => (Q.orthogonalProjectionOnto ((M*X) v)).prop) X
  have z : |⟪vec (Q.starProjection*(M*X)),vec X⟫| ≤ 2*(finrank ℝ Q:ℝ) := by
    refine c.trans (le_trans (mul_le_mul ((rows_bound Q (M*X)).trans
      (mul_le_mul_of_nonneg_left a (by positivity)))
      (mul_le_of_le_one_right (by positivity) p) (by positivity) (by positivity)) ?_)
    rw [mul_right_comm,← sq,Real.sq_sqrt (by positivity),mul_comm]
  have q : |⟪vec (Qᗮ.starProjection*(M*X)),vec X⟫| ≤ (finrank ℝ E:ℝ)*δ := by
    rw [← Real.norm_eq_abs]
    refine (norm_inner_le_norm (𝕜 := ℝ) (vec (Qᗮ.starProjection*(M*X))) (vec X)).trans ?_
    refine (mul_le_mul (vec_small b) ((vec_small p).trans_eq (mul_one _))
      (norm_nonneg _) (mul_nonneg (by positivity) ((norm_nonneg _).trans b))).trans_eq ?_
    rw [mul_right_comm,← sq,Real.sq_sqrt (by positivity)]
  rw [abs_mul,abs_of_nonneg wp,real_inner_comm (vec (M*X)) (vec X)]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ wp) fit
  have e := (abs_add_le _ _).trans (add_le_add z q)
  have t : vec (M*X) = vec (Q.starProjection*(M*X)) + vec (Qᗮ.starProjection*(M*X)) := by
    rw [← vec_add,← add_mul,Q.starProjection_orthogonal,add_sub_cancel]
    rfl
  rw [t,inner_add_left]
  exact e

end Sketch
end BGT.Gap.Power.Rotations
