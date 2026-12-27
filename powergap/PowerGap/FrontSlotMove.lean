/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSlotTrace

/-! Operator commutation is equivalent to stability of all bilinear coefficients. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open ContinuousLinearMap
variable {W : E →L[ℝ] E}

theorem move_formula (W : E →L[ℝ] E) (X : Rot E) (x y : E) :
    ⟪W (X x),X y⟫-⟪W x,y⟫ = ⟪(W*op X-op X*W) x,X y⟫ := by
  change _ = ⟪W (X x)-X (W x),X y⟫
  rw [inner_sub_left,X.inner_map_map]

theorem move_test (fix : commError W X ≤ η) (x y : E) :
    |⟪W (X x),X y⟫-⟪W x,y⟫| ≤ η*‖x‖*‖y‖ := by
  rw [move_formula,← Real.norm_eq_abs]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [X.norm_map]
  exact mul_le_mul_of_nonneg_right (((W*op X-op X*W).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right fix (norm_nonneg x))) (norm_nonneg _)

theorem move_of_test (p : 0 ≤ η)
    (fix : ∀ x y, |⟪W (X x),X y⟫-⟪W x,y⟫| ≤ η*‖x‖*‖y‖) : commError W X ≤ η := by
  apply opNorm_le_bound _ p
  intro x
  by_cases h : (W*op X-op X*W) x = 0
  · rw [h,norm_zero]
    positivity
  have u := fix x (X.symm ((W*op X-op X*W) x))
  rw [move_formula,X.apply_symm_apply,real_inner_self_eq_norm_sq,
    abs_of_nonneg (sq_nonneg _),X.symm.norm_map,sq] at u
  exact le_of_mul_le_mul_right u (norm_pos_iff.mpr h)


end Front
end BGT.Gap.Power.Rotations
