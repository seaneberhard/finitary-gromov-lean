/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PairBudget

/-! The first marginal of a unit tensor is a positive contraction of trace one. The matrix identification is compatible with transposition, contractions and orthogonal changes of basis. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open TensorProduct ContinuousLinearMap
open scoped RealInnerProductSpace

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
  {v w : E ⊗[ℝ] F}

theorem mat_swap (v : E ⊗[ℝ] F) :
    mat (commIsometry ℝ E F v) = adjoint (mat v) := by
  ext x
  apply ext_inner_right ℝ
  intro y
  rw [mat_inner,adjoint_inner_left,real_inner_comm _ x,mat_inner]
  exact (commIsometry ℝ E F).inner_map_map v (x ⊗ₜ[ℝ] y)

theorem mat_action (U : Rot E) (W : Rot F) (v : E ⊗[ℝ] F) (y : F) :
    mat (congrIsometry U W v) (W y) = U (mat v y) := by
  apply ext_inner_right ℝ
  intro z
  obtain ⟨x,rfl⟩ := U.surjective z
  rw [mat_inner,U.inner_map_map,mat_inner]
  exact (congrIsometry U W).inner_map_map v (x ⊗ₜ[ℝ] y)

def marginal (v : E ⊗[ℝ] F) : E →L[ℝ] E := (mat v).comp (adjoint (mat v))

theorem marginal_inner (v : E ⊗[ℝ] F) (x y : E) :
    ⟪marginal v x,y⟫ = ⟪adjoint (mat v) x,adjoint (mat v) y⟫ := by
  rw [marginal,comp_apply,adjoint_inner_right]

theorem marginal_sq (v : E ⊗[ℝ] F) (x : E) :
    ⟪marginal v x,x⟫ = ‖adjoint (mat v) x‖^2 := by
  rw [marginal_inner,real_inner_self_eq_norm_sq]

theorem marginal_cov (h : ‖v‖ ≤ 1) : Covariance (marginal v) := by
  refine ⟨?_,fun x => (sq_nonneg _).trans_eq (marginal_sq v x).symm,?_⟩
  · intro x y
    change ⟪marginal v x,y⟫ = ⟪x,marginal v y⟫
    rw [real_inner_comm _ x,marginal_inner,marginal_inner,real_inner_comm]
  intro b
  simp only [marginal_sq,← mat_swap,← pair_norm b,LinearIsometryEquiv.norm_map]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (one_pow _)

theorem marginal_move (U : Rot E) (W : Rot F) (v : E ⊗[ℝ] F) :
    marginal (congrIsometry U W v) = act U (marginal v) := by
  have s : commIsometry ℝ E F (congrIsometry U W v) = congrIsometry W U (commIsometry ℝ E F v) := by
    induction v using TensorProduct.inductionOn with
    | tmul x y => rfl
    | add x y a b => rw [map_add,map_add,map_add,map_add,a,b]
  ext x
  obtain ⟨y,rfl⟩ := U.surjective x
  change mat (congrIsometry U W v) (adjoint (mat (congrIsometry U W v)) (U y)) =
    U (mat v (adjoint (mat v) (U.symm (U y))))
  rw [U.symm_apply_apply,← mat_swap,s,mat_action,mat_action,mat_swap]

theorem mat_slice (v : E ⊗[ℝ] F ⊗[ℝ] G) (y : F) (z : G) :
    mat (mat v z) y = mat (assocIsometry ℝ E F G v) (y ⊗ₜ[ℝ] z) := by
  apply ext_inner_right ℝ
  intro x
  rw [mat_inner,mat_inner,mat_inner]
  exact ((assocIsometry ℝ E F G).inner_map_map v (x ⊗ₜ[ℝ] y ⊗ₜ[ℝ] z)).symm

theorem rectangular_gram (D : E →L[ℝ] F) : ‖(adjoint D).comp D‖ = ‖D‖^2 := by
  refine le_antisymm ((opNorm_comp_le _ _).trans (by rw [adjoint.norm_map,sq])) ?_
  have bound : ‖D‖ ≤ √‖(adjoint D).comp D‖ := by
    apply opNorm_le_bound _ (by positivity)
    intro v
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (norm_nonneg _),← real_inner_self_eq_norm_sq,
      ← D.adjoint_inner_left]
    have h : ‖((adjoint D).comp D) v‖ ≤ ‖(adjoint D).comp D‖*‖v‖ := ((adjoint D).comp D).le_opNorm _
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  simpa only [Real.sq_sqrt (norm_nonneg _)] using pow_le_pow_left₀ (norm_nonneg _) bound 2

theorem marginal_norm (v : E ⊗[ℝ] F) : ‖marginal v‖ = ‖mat v‖^2 := by
  have k := rectangular_gram (adjoint (mat v))
  rw [adjoint_adjoint,adjoint.norm_map] at k
  exact k

end BGT.Gap.Power.Rotations
