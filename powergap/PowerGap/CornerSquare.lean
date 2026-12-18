/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AdTrace

/-! The tensor square of a matrix multiplies and takes traces as expected. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {A B J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {V W U : Rot E}
  {H T : Submodule ℝ (E ⊗[ℝ] E)} {r s δ ε : ℝ}
  {L l k t e j : ℕ}

def tensorBoth (A : E →L[ℝ] E) : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E) :=
  (TensorProduct.map A.toLinearMap A.toLinearMap).toContinuousLinearMap

theorem both_pure (A : E →L[ℝ] E) (x y : E) :
    tensorBoth A (x ⊗ₜ[ℝ] y) = A x ⊗ₜ[ℝ] A y := by
  rw [tensorBoth,LinearMap.coe_toContinuousLinearMap',TensorProduct.map_tmul]
  rfl

theorem both_mul (A B : E →L[ℝ] E) :
    tensorBoth (A*B) = tensorBoth A * tensorBoth B := by
  apply ContinuousLinearMap.ext
  intro v
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    change _ = tensorBoth A (tensorBoth B (x ⊗ₜ[ℝ] y))
    rw [both_pure,both_pure,both_pure]; rfl
  | add x y a b => rw [map_add,map_add,a,b]

theorem both_ad (V : Rot E) : tensorBoth (op V) = op (adRot V) := by
  apply ContinuousLinearMap.ext
  intro v
  induction v using TensorProduct.inductionOn with
  | tmul x y => rw [both_pure]; rfl
  | add x y a b => rw [map_add,map_add,a,b]

theorem both_trace (A : E →L[ℝ] E) : realTr (tensorBoth A) = realTr A ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  rw [realTr_basis (b.tensorProduct b),realTr_basis b,sq,sum_mul_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [OrthonormalBasis.tensorProduct_apply',both_pure,inner_tmul]

theorem both_adj (A : E →L[ℝ] E) : adjoint (tensorBoth A) = tensorBoth (adjoint A) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  rw [adjoint_inner_left]
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    induction w using TensorProduct.inductionOn with
    | tmul z u =>
      rw [both_pure,both_pure,inner_tmul,inner_tmul,adjoint_inner_left,adjoint_inner_left]
    | add v w h k => rw [map_add,inner_add_right,inner_add_right,h,k]
  | add x y a b => rw [map_add,inner_add_left,inner_add_left,a,b]

end Sketch
end BGT.Gap.Power.Rotations
