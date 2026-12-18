/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.QuadraticBessel

/-! Row and column Gram sums for a rectangular matrix series. The off-diagonal sum of squares is the squared Hilbert–Schmidt norm on the other side. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace ContinuousLinearMap TensorProduct
variable {I : Type} [Fintype I]
  {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  (e : OrthonormalBasis I ℝ F)

def leftGram (A : X →L[ℝ] Y) := (adjoint A).comp A

def columns (A : I → X →L[ℝ] Y) := ∑ i, vec (leftGram (A i))

def rows (A : I → X →L[ℝ] Y) := columns (fun i => adjoint (A i))

def gramArray (A : I → X →L[ℝ] Y) (i j : I) := vec ((adjoint (A i)).comp (A j))

theorem leftGram_self (A : X →L[ℝ] Y) (x y : X) :
    ⟪leftGram A x,y⟫ = ⟪A x,A y⟫ := adjoint_inner_left _ _ _

theorem columns_eval (A : I → X →L[ℝ] Y) (x y : X) :
    ⟪mat (columns A) x,y⟫ = ∑ i, ⟪A i x,A i y⟫ := by
  simp only [columns,map_sum,_root_.sum_apply,sum_inner,mat_vec,leftGram_self]

theorem columns_test (A : I → X →L[ℝ] Y) (x : X) :
    ⟪mat (columns A) x,x⟫ = ∑ i, ‖A i x‖^2 := by
  simp only [columns_eval,real_inner_self_eq_norm_sq]

theorem cross_gram (A B : X →L[ℝ] Y) :
    ‖vec ((adjoint A).comp B)‖^2 =
      ⟪vec (leftGram (adjoint A)),vec (leftGram (adjoint B))⟫ := by
  rw [vec_square,vec_trace,leftGram,leftGram,adjoint_comp,adjoint_comp]
  simp only [adjoint_adjoint]
  change realTr (((adjoint B).comp A).comp ((adjoint A).comp B)) =
    realTr ((A.comp (adjoint A)).comp (B.comp (adjoint B)))
  rw [ContinuousLinearMap.comp_assoc,realTr_rect (adjoint B)]
  simp only [ContinuousLinearMap.comp_assoc]

theorem gram_array_sq (A : I → X →L[ℝ] Y) :
    arraySq (gramArray A) = ‖rows A‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [rows,columns,sum_inner,inner_sum,arraySq,gramArray,cross_gram]
  exact sum_comm

theorem gram_diagonal_sum (A : I → X →L[ℝ] Y) :
    diagonalSum (gramArray A) = columns A := rfl

end Sketch
end BGT.Gap.Power.Rotations
