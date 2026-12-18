/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MixedCauchy

/-! Factor a lifted marginal as a contraction and its adjoint. The quadratic form is the squared norm of the contraction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D U A B C E : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype U] [Fintype A] [Fintype B] [Fintype C]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s t : Finset I} {v : (I → D) → E} {θ δ : ℝ}

variable {X Y : Type} [Fintype X] [Fintype Y]
variable {e : (I → D) ≃ U × A × B × C} {d : (I → D) ≃ X × Y}

def reduceRow (d : (I → D) ≃ X × Y) (v : (I → D) → E)
    (f : Rows (I → D) E) (y z : Y) :=
  ∑ a, ⟪v (d.symm (a,z)),f (d.symm (a,y))⟫

omit [FiniteDimensional ℝ E] [Fintype I] [DecidableEq I] [Fintype D] [Fintype Y] in
theorem reduceRow_def (v : (I → D) → E) (f : Rows (I → D) E) (y z : Y) :
    reduceRow d v f y z = ∑ a, ⟪v (d.symm (a,z)),f (d.symm (a,y))⟫ := rfl

theorem reduced_row (h : Cooperates s d) (v : (I → D) → E)
    (f : Rows (I → D) E) (a : X) (y : Y) :
    block v s f (d.symm (a,y)) =
      ∑ z, reduceRow d v f y z • v (d.symm (a,z)) := by
  rw [block_row h,sum_comm]
  simp only [reduceRow,Finset.sum_smul]

theorem reduced_energy (h : Cooperates s d) (v : (I → D) → E)
    (f : Rows (I → D) E) :
    ⟪block v s f,f⟫ = ∑ y, ∑ z, reduceRow d v f y z ^ 2 := by
  rw [block_form h (EuclideanSpace.basisFun X ℝ)]
  simp only [raw_energy,tile,pack_inner,reduceRow]

theorem overlap_mass (h : Cooperates s d) (v : (I → D) → E) :
    ⟪block v s (WithLp.toLp 2 v),WithLp.toLp 2 v⟫ =
      ∑ y, ∑ z, (∑ a, ⟪v (d.symm (a,y)),v (d.symm (a,z))⟫)^2 := by
  rw [reduced_energy h,sum_comm]
  rfl

end Sketch
end BGT.Gap.Power.Rotations
