/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CornerSquare
public import PowerGap.ProbeFourth
public import PowerGap.Rows

/-! Mixed tensor products and Hilbert–Schmidt pairings. -/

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
def rectOp (A B : E →L[ℝ] E) : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E) :=
  (TensorProduct.map A.toLinearMap B.toLinearMap).toContinuousLinearMap

theorem rectOp_pure (A B : E →L[ℝ] E) (x y : E) :
    rectOp A B (x ⊗ₜ[ℝ] y) = A x ⊗ₜ[ℝ] B y := by
  rw [rectOp,LinearMap.coe_toContinuousLinearMap',TensorProduct.map_tmul]
  rfl

theorem rectOp_mul (A B C D : E →L[ℝ] E) :
    rectOp (A*C) (B*D) = rectOp A B * rectOp C D := by
  apply ContinuousLinearMap.ext
  intro v
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    change _ = rectOp A B (rectOp C D (x ⊗ₜ[ℝ] y))
    rw [rectOp_pure,rectOp_pure,rectOp_pure]; rfl
  | add x y a b => rw [map_add,map_add,a,b]

theorem rectOp_trace (A B : E →L[ℝ] E) : realTr (rectOp A B) = realTr A * realTr B := by
  let b := stdOrthonormalBasis ℝ E
  rw [realTr_basis (b.tensorProduct b),realTr_basis b,realTr_basis b,sum_mul_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [OrthonormalBasis.tensorProduct_apply',rectOp_pure,inner_tmul]

theorem rectOp_adj (A B : E →L[ℝ] E) : adjoint (rectOp A B) = rectOp (adjoint A) (adjoint B) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  rw [adjoint_inner_left]
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    induction w using TensorProduct.inductionOn with
    | tmul z u =>
      rw [rectOp_pure,rectOp_pure,inner_tmul,inner_tmul,adjoint_inner_left,adjoint_inner_left]
    | add v w h k => rw [map_add,inner_add_right,inner_add_right,h,k]
  | add x y a b => rw [map_add,inner_add_left,inner_add_left,a,b]

theorem rectOp_vec (A B D : E →L[ℝ] E) :
    rectOp A B (vec D) = vec (A*D*adjoint B) := by
  apply mat_injective
  rw [mat_vec]
  ext y
  apply ext_inner_right ℝ
  intro x
  rw [mat_inner,← adjoint_inner_right,rectOp_adj,rectOp_pure,← mat_inner,mat_vec,
    adjoint_inner_right]
  rfl

theorem rectOp_inner (A B C D : E →L[ℝ] E) :
    ⟪vec (rectOp A B), vec (rectOp C D)⟫ = ⟪vec A, vec C⟫ * ⟪vec B, vec D⟫ := by
  rw [vec_trace,rectOp_adj,← rectOp_mul,rectOp_trace,vec_trace,vec_trace]

end Sketch
end BGT.Gap.Power.Rotations
