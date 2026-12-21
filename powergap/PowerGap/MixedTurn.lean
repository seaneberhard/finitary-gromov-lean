/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RectangularTensor
public import PowerGap.RotationDistance
public import PowerGap.LocalMetric

/-! A noncommutation test using two orthogonal families. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A B D : E →L[ℝ] E} {x y z : E ⊗[ℝ] E} {U V : Rot E} {r : ℕ}

def crossTurn (V U : Rot E) (z : E ⊗[ℝ] E) :=
  rectOp (op V) (mat z) (vec (op U))

theorem cross_eq (V U : Rot E) : crossTurn V U (point V) = point (V*U*V⁻¹) := by
  rw [crossTurn,rectOp_vec,point,point,frame,frame,map_smul,mat_vec,
    map_smulₛₗ,starRingEnd_apply,star_trivial,adj_op_inv,mul_smul_comm,vec_smul,map_mul op,map_mul op]

theorem cross_sub (V U : Rot E) (x y : E ⊗[ℝ] E) :
    ‖crossTurn V U x - crossTurn V U y‖ ≤ ‖x-y‖ := by
  rw [crossTurn,crossTurn,rectOp_vec,rectOp_vec,← vec_sub,← mul_sub,← map_sub,← map_sub,
    ← map_mul op]
  exact (vec_left_contraction (norm_op (V*U)) _).trans_eq (by rw [vec_adjoint,vec_mat])

variable [Nontrivial E]

theorem cross_near (h : ce U V ≤ 1) :
    1/2 ≤ ⟪crossTurn V U (point V),point U⟫ := by
  have c : separation (V*U*V⁻¹) U ≤ 1 := by
    rw [← separation_right V,mul_assoc _ V⁻¹,inv_mul_cancel,mul_one,separation_symm]
    exact (separation_le _ _).trans h
  have a := pow_le_pow_left₀ (norm_nonneg _) c 2
  rw [norm_sub_sq_real,point_unit,point_unit] at a
  rw [cross_eq]
  linarith

theorem cross_score (h : ce U V ≤ 1) (w : ‖x‖ ≤ 1) (p : ‖point U-x‖ ≤ 1/5)
    (q : ‖point V-z‖ ≤ 1/5) :
    1/10 ≤ ⟪vec (rectOp (op V) (mat z)),x ⊗ₜ[ℝ] vec (op U)⟫ := by
  rw [← mat_inner,mat_vec]
  have a := (real_inner_le_norm (crossTurn V U (point V)) (point U-x)).trans
    (mul_le_mul_of_nonneg_left p (norm_nonneg _))
  rw [inner_sub_right,cross_eq,point_unit] at a
  have b := (real_inner_le_norm (crossTurn V U (point V)-crossTurn V U z) x).trans
    (mul_le_mul ((cross_sub V U _ _).trans q) w (norm_nonneg _) (by norm_num))
  rw [inner_sub_left,cross_eq] at b
  have c := cross_near h
  rw [cross_eq] at c
  change 1/10 ≤ ⟪crossTurn V U z,x⟫
  linarith

end Sketch
end BGT.Gap.Power.Rotations
