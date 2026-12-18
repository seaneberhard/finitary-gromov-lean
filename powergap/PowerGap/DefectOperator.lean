/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SignedConjugation

/-! The displacement of a rotation has identical left and right squared moduli. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}

def defect (X : Rot E) := (op X-1)*adjoint (op X-1)

theorem defect_expand (X : Rot E) :
    defect X = -((op X-1)+(op X⁻¹-1)) := by
  rw [defect,map_sub,adj_op_inv,adjoint_one,sub_mul,mul_sub,← map_mul op,
    mul_inv_cancel,map_one,mul_one,one_mul]
  abel

theorem defect_inv (X : Rot E) : defect X⁻¹ = defect X := by
  rw [defect_expand,defect_expand,inv_inv,add_comm]

theorem defect_symm (X : Rot E) : adjoint (defect X) = defect X := by
  rw [defect,transpose_mul,adjoint_adjoint]

theorem defect_right (X : Rot E) : adjoint (op X-1)*(op X-1) = defect X := by
  conv => rhs; rw [← defect_inv,defect]
  simp only [map_sub,adj_op_inv,adjoint_one,inv_inv]

theorem defect_trace (X : Rot E) : tau (defect X) = ‖vector X‖^2 := by
  rw [vector_eq,frame_square,defect_right]

theorem defect_bound (X : Rot E) : ‖defect X‖ ≤ 4 := by
  have b : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := by simpa only [map_one] using norm_op (1 : Rot E)
  have c : ‖op X-1‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith only [norm_op X,b])
  rw [defect]
  refine (norm_mul_le _ _).trans ?_
  rw [adjoint.norm_map,← sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) c 2).trans (by norm_num)

theorem defect_action (U X : Rot E) : defect (U*X*U⁻¹) = spun (defect X) U := by
  rw [defect_expand,defect_expand,spun,adj_op_inv,mul_inv_rev,mul_inv_rev,inv_inv,
    ← mul_assoc]
  simp only [mul_add,add_mul,mul_sub,sub_mul,mul_neg,neg_mul,mul_one,
    ← map_mul op,mul_inv_cancel,map_one]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
