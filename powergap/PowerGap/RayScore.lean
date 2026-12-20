/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RayMiddle

/-! Energy of the conditional mean on the complement of an exceptional subspace. -/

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

def rayMean (P : Submodule ℝ E) (a : Finset (Rot E)) := rotMean a * Pᗮ.starProjection

def rayScore (P : Submodule ℝ E) (a : Finset (Rot E)) := ‖frame (rayMean P a)‖^2

theorem rayMean_small (P : Submodule ℝ E) (h : a.Nonempty) : ‖rayMean P a‖ ≤ 1 :=
  mul_small (small_rotMean h) Pᗮ.starProjection_norm_le

theorem rayMean_image (P : Submodule ℝ E) (a : Finset (Rot E)) (x : E) :
    adjoint (rayMean P a) x ∈ Pᗮ := by
  rw [rayMean,transpose_mul,proj_adj]
  exact Pᗮ.starProjection_apply_mem _

theorem ray_frame_left (p : ‖B‖ ≤ 1) (C : E →L[ℝ] E) :
    ‖frame (B*C)‖^2 ≤ ‖frame C‖^2 := by
  rw [frame,norm_smul,mul_pow,frame,norm_smul,mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  let b := stdOrthonormalBasis ℝ E
  rw [vec_norm b,vec_norm b]
  refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  exact (B.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) p)

theorem ray_frame_right (p : ‖B‖ ≤ 1) (C : E →L[ℝ] E) :
    ‖frame (C*B)‖^2 ≤ ‖frame C‖^2 := by
  rw [← ray_frame_adjoint (C*B),transpose_mul,← ray_frame_adjoint C]
  exact ray_frame_left ((adjoint.norm_map _).le.trans p) _

theorem ray_project (P : Submodule ℝ E) (D M : E →L[ℝ] E) :
    ⟪frame D,frame (M*P.starProjection)⟫ = ⟪frame (D*P.starProjection),frame M⟫ := by
  rw [frame_inner,frame_inner,transpose_mul,proj_adj,← mul_assoc,tau_comm,← mul_assoc]

theorem ray_dot_split (P : Submodule ℝ E) (D M : E →L[ℝ] E) :
    ⟪frame D,frame M⟫ = ⟪frame (D*P.starProjection),frame M⟫ +
      ⟪frame (D*Pᗮ.starProjection),frame M⟫ := by
  rw [show Pᗮ.starProjection = 1 - P.starProjection from P.starProjection_orthogonal,mul_sub,mul_one,frame_sub,inner_sub_left]
  ring

theorem ray_score_split (P : Submodule ℝ E) (D : E →L[ℝ] E) :
    ‖frame D‖^2 = ‖frame (D*P.starProjection)‖^2 + ‖frame (D*Pᗮ.starProjection)‖^2 := by
  have eq (W : Submodule ℝ E) :
      ⟪frame (D*W.starProjection),frame D⟫ = ‖frame (D*W.starProjection)‖^2 := by
    rw [← real_inner_self_eq_norm_sq,ray_project W _ D,mul_assoc]
    have f : W.starProjection * W.starProjection = W.starProjection := by
      ext x
      exact starProjection_eq_self_iff.mpr (W.starProjection_apply_mem _)
    rw [f]
  rw [← real_inner_self_eq_norm_sq (frame D),ray_dot_split P D D,eq P,eq Pᗮ]

theorem ray_score_le (P : Submodule ℝ E) (a : Finset (Rot E)) : rayScore P a ≤ meanScore a :=
  ray_frame_right Pᗮ.starProjection_norm_le _

theorem ray_score_cost (P : Submodule ℝ E) (h : a.Nonempty) :
    meanScore a ≤ rayScore P a + exceptionalRatio P := by
  rw [meanScore,ray_score_split P,add_comm]
  exact add_le_add le_rfl ((ray_frame_left (small_rotMean h) _).trans (ray_ratio P))

end Sketch
end BGT.Gap.Power.Rotations
