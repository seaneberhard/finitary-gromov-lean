/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RecordBounds
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.Trace

/-! Real tensors of order two as matrices. The action on the two slots becomes orthogonal conjugation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open ContinuousLinearMap TensorProduct InnerProductSpace
open scoped RealInnerProductSpace

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def mat : E ⊗[ℝ] F →L[ℝ] (F →L[ℝ] E) :=
  (TensorProduct.lift (LinearMap.mk₂ ℝ (fun x : E => fun y : F => rankOne ℝ x y)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp))).toContinuousLinearMap

theorem mat_pure (x : E) (y : F) : mat (x ⊗ₜ[ℝ] y) = rankOne ℝ x y := by
  unfold mat
  rw [LinearMap.coe_toContinuousLinearMap',TensorProduct.lift.tmul]
  rfl

theorem mat_inner (t : E ⊗[ℝ] F) (x : E) (y : F) : ⟪mat t y,x⟫ = ⟪t,x ⊗ₜ[ℝ] y⟫ := by
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    rw [mat_pure,rankOne_apply,real_inner_smul_left,TensorProduct.inner_tmul,mul_comm]
  | add u v a b => rw [map_add,add_apply,inner_add_left,inner_add_left,a,b]

theorem mat_bound : ‖(mat : E ⊗[ℝ] F →L[ℝ] (F →L[ℝ] E))‖ ≤ 1 := by
  apply opNorm_le_bound₂ _ zero_le_one
  intro t y
  by_cases e : mat t y = 0
  · rw [e,norm_zero]; positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr e)
  rw [← sq,← real_inner_self_eq_norm_sq,mat_inner]
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  refine (norm_inner_le_norm (𝕜 := ℝ) t (mat t y ⊗ₜ[ℝ] y)).trans_eq ?_
  rw [norm_tmul,one_mul]; ring

set_option maxHeartbeats 500000 in
theorem mat_op (t : E ⊗[ℝ] F) : ‖mat t‖ ≤ ‖t‖ :=
  ((mat (E := E) (F := F)).le_opNorm t).trans
    (mul_le_of_le_one_left (norm_nonneg _) (mat_bound (E := E) (F := F)))

theorem mat_act (U : Rot E) (t : E ⊗[ℝ] E) :
    mat (congrIsometry U U t) = act U (mat t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    change mat (U x ⊗ₜ[ℝ] U y) = _
    rw [mat_pure,mat_pure]
    ext z
    change rankOne ℝ (U x) (U y) z = U (rankOne ℝ x y (U.symm z))
    rw [rankOne_apply,rankOne_apply,map_smul,← U.inner_map_map y (U.symm z),
      U.apply_symm_apply]
  | add u v a b => rw [map_add,map_add,map_add,a,b,act,act,act,mul_add,add_mul]

theorem mat_injective :
    Function.Injective (mat : E ⊗[ℝ] F →L[ℝ] (F →L[ℝ] E)) := by
  intro u v h
  apply TensorProduct.ext_iff_inner_right.mpr
  intro x y
  rw [← mat_inner,← mat_inner,h]

end BGT.Gap.Power.Rotations
