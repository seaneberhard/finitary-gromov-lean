/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.JointEnergy

/-! A small change in each signed row has an exact expansion in the padded product of lists. The original tests form a subfamily. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct
variable {I D M E : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : Rot E} {δ ε : ℝ}

variable [DecidableEq D] [DecidableEq M]

def rowLift (h : I → M → D → ℝ) (i : I) (m : M) : M ⊕ D → ℝ :=
  Sum.elim (diag m) (h i m)

def rowCoeff (h : I → M → D → ℝ) (y : I → M) (z : I → M ⊕ D) :=
  ∏ i, rowLift h i (y i) (z i)

theorem rowLift_eval (v : (I → D) → E) (u : I → Table M D)
    (h : I → M → D → ℝ) (y : I → M) :
    ∑ z, rowCoeff h y z • rowEval v (paddedRow u) z =
      rowEval v (basicRow u+h) y := by
  simp only [rowCoeff,rowEval,mix,smul_sum,smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i z => rowLift h i (y i) z * paddedRow u i z (x i))]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_sum_type]
  simp [rowLift,paddedRow,diag,ite_mul,mul_ite]

omit [DecidableEq D] [DecidableEq M] [Fintype M] in
theorem lifted_test (b : OrthonormalBasis D ℝ E) (v : (I → D) → E)
    (u : I → Table M D) (V : Rot E) (y : I → M) :
    rowEval v (basicRow u + fun i m x =>
      ⟪V (signedRow b (u i) m)-signedRow b (u i) m,b x⟫) y =
      test b v (fun i => V (signedRow b (u i) (y i))) := by
  simp only [rowEval,basicRow,mix,test,Pi.add_apply,inner_sub_left,row_inner,add_sub_cancel]

omit [DecidableEq M] in
theorem basic_energy (u : I → Table M D) (v : (I → D) → E) :
    ∑ y, ‖rowEval v (basicRow u) y‖^2 ≤ padEnergy u v := by
  classical
  let j : (I → M) → (I → M ⊕ D) := fun y i => .inl (y i)
  have inj : Function.Injective j := by
    intro y z e
    exact funext fun i => Sum.inl.inj (congrFun e i)
  have h : ∑ z ∈ univ.image j, ‖rowEval v (paddedRow u) z‖^2 ≤ padEnergy u v :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  rw [sum_image inj.injOn] at h
  exact h

end Sketch
end BGT.Gap.Power.Rotations
