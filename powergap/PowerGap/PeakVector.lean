/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Marginal

/-! Normalize the contracting vector before estimating a large eigenvalue. A bound on the contraction then gives its square for the covariance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module TensorProduct ContinuousLinearMap
open scoped RealInnerProductSpace
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem peak_vector (T : E ⊗[ℝ] F) (y : E) :
    ∃ z : F, ‖z‖ ≤ 1 ∧ ⟪marginal T y,y⟫ = |⟪y,mat T z⟫|^2 := by
  let x := adjoint (mat T) y
  have base : ⟪marginal T y,y⟫ = ‖x‖^2 := by
    rw [marginal,comp_apply,← adjoint_inner_right,real_inner_self_eq_norm_sq]
  by_cases h : x = 0
  · exact ⟨0,by simp,by simp [base,h]⟩
  have p := norm_pos_iff.mpr h
  refine ⟨‖x‖⁻¹ • x,?_,?_⟩
  · rw [norm_smul,norm_inv,Real.norm_of_nonneg p.le,inv_mul_cancel₀ p.ne']
  rw [base,← adjoint_inner_left,real_inner_smul_right]
  change ‖x‖^2 = |‖x‖⁻¹*⟪x,x⟫|^2
  rw [real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ p.ne',sq_abs,sq]

end BGT.Gap.Power.Rotations
