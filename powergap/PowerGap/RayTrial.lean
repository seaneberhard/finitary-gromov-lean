/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RayScore

/-! The exact cross term in a twisted product for a prescribed test matrix. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K B C : E →L[ℝ] E}
  {U V : Rot E} {x y z : E} {law : Law E} {t : ℕ}

set_option exponentiation.threshold 25000000

variable {a b c : Finset (Rot E)} {D M T : E →L[ℝ] E} {X Y Z : Rot E}
  {δ ε l u r v : ℝ}

theorem ray_dot (P : Submodule ℝ E) (a b : Finset (Rot E)) :
    ⟪frame (rotMean b),frame (rayMean P a)⟫ =
      ⟪frame (rayMean P b),frame (rayMean P a)⟫ := by
  rw [rayMean,rayMean,ray_project Pᗮ (rotMean b) (rotMean a),
    ray_project Pᗮ _ (rotMean a),mul_assoc]
  have f : Pᗮ.starProjection * Pᗮ.starProjection = Pᗮ.starProjection := by
    ext x
    exact starProjection_eq_self_iff.mpr (Pᗮ.starProjection_apply_mem _)
  rw [f]

theorem ray_mean_id (P : Submodule ℝ E) (a : Finset (Rot E)) :
    (𝔼 X ∈ a, ⟪point X,frame (rayMean P a)⟫) = rayScore P a := by
  rw [mean_dot,ray_dot P a a,rayScore]
  exact real_inner_self_eq_norm_sq (frame (rayMean P a))

theorem ray_cross (a : Finset (Rot E)) (N : E →L[ℝ] E) (U : Rot E) :
    (𝔼 X ∈ a, 𝔼 Y ∈ a, ⟪frame N,frame (shifted N U (X*U*Y⁻¹))⟫) =
      ⟪frame (N*op U*adjoint N),frame (rotMean a*op U*adjoint (rotMean a))⟫ := by
  let D := rotMean a
  let L := N * op U⁻¹
  have w (X : Rot E) : (𝔼 Y ∈ a, ⟪frame N,frame (shifted N U (X*U*Y⁻¹))⟫) =
      tau (adjoint N * op X * (op U * adjoint D * L)) := by
    rw [← show (𝔼 Y ∈ a, tau ((adjoint N * op X * op U) * op Y⁻¹ * L)) =
      tau (adjoint N * op X * (op U * adjoint D * L)) by
        rw [mean_adjoint]; simp only [D,mul_assoc]]
    apply expect_congr rfl
    intro Y _
    simp only [shifted,frame_inner,map_mul op,mul_assoc,L]
  simp_rw [w]
  rw [mean_linear,frame_inner,transpose_mul,transpose_mul,adjoint_adjoint,adj_op_inv]
  simp only [D,L,mul_assoc]
  rw [show N*(op U⁻¹*(adjoint N*(rotMean a*(op U*adjoint (rotMean a))))) =
      (N*op U⁻¹)*(adjoint N*(rotMean a*(op U*adjoint (rotMean a)))) by rw [mul_assoc],
    tau_comm (N*op U⁻¹)]
  simp only [mul_assoc]

def rayTest (P : Submodule ℝ E) (a : Finset (Rot E)) (U : Rot E) (p : Rot E × Rot E) :=
  2*(⟪point p.1,frame (rayMean P a)⟫ + ⟪point p.2,frame (rayMean P a)⟫) -
    2*rayScore P a - 2*⟪frame (rayMean P a),frame (shifted (rayMean P a) U (p.1*U*p.2⁻¹))⟫

theorem ray_test_mean (P : Submodule ℝ E) (h : a.Nonempty) (U : Rot E) :
    (𝔼 p ∈ a ×ˢ a, rayTest P a U p) = 2*rayScore P a -
      2*⟪frame (rayMean P a*op U*adjoint (rayMean P a)),
        frame (rotMean a*op U*adjoint (rotMean a))⟫ := by
  rw [expect_product]
  simp only [rayTest,expect_sub_distrib,← mul_expect,expect_add_distrib,expect_const h,
    ray_mean_id,ray_cross]
  ring

end Sketch
end BGT.Gap.Power.Rotations
