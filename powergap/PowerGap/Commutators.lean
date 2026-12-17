/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiagonalOps

/-! Operator norm commutator errors under orthogonal conjugation. Taking the transpose leaves the error unchanged. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open ContinuousLinearMap Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {D H : E →L[ℝ] E} {U : Rot E} {ε η d k : ℝ}

def commError (D : E →L[ℝ] E) (U : Rot E) := ‖D * op U - op U * D‖

theorem commError_nonneg (D : E →L[ℝ] E) (U : Rot E) : 0 ≤ commError D U := norm_nonneg _

theorem commError_as_conjugate (D : E →L[ℝ] E) (U : Rot E) :
    commError D U = ‖D - op U * D * op U⁻¹‖ := by
  unfold commError
  rw [← op_right U⁻¹,sub_mul,mul_assoc D,← map_mul,mul_inv_cancel,map_one,mul_one]

theorem commError_mul (hd : commError D U ≤ ε) (hh : commError H U ≤ η)
    (nd : ‖D‖ ≤ d) (nh : ‖H‖ ≤ k) : commError (D*H) U ≤ d*η+ε*k := by
  have eq : D*H*op U-op U*(D*H) = D*(H*op U-op U*H)+(D*op U-op U*D)*H := by
    rw [mul_sub,sub_mul,mul_assoc,mul_assoc,mul_assoc]
    abel
  rw [commError,eq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans (mul_le_mul nd hh (norm_nonneg _) ((norm_nonneg _).trans nd))
  exact (norm_mul_le _ _).trans (mul_le_mul hd nh (norm_nonneg _) ((commError_nonneg _ _).trans hd))

theorem commError_add (hd : commError D U ≤ ε) (hh : commError H U ≤ η) :
    commError (D+H) U ≤ ε+η := by
  rw [commError,add_mul,mul_add,add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add hd hh)

theorem commError_neg (D : E →L[ℝ] E) (U : Rot E) : commError (-D) U = commError D U := by
  rw [commError,neg_mul,mul_neg,← neg_sub',norm_neg]
  rfl

theorem commError_smul (D : E →L[ℝ] E) (U : Rot E) (c : ℝ) :
    commError (c • D) U = |c| *commError D U := by
  rw [commError,smul_mul_assoc,mul_smul_comm,← smul_sub,norm_smul,Real.norm_eq_abs]
  rfl

variable [FiniteDimensional ℝ E]

theorem commError_adjoint (D : E →L[ℝ] E) (U : Rot E) :
    commError (adjoint D) U = commError D U := by
  rw [commError_as_conjugate,commError_as_conjugate,← adjoint.norm_map (D-_),
    map_sub,transpose_mul,transpose_mul,counit,counit]
  change ‖adjoint D - op U * adjoint D * op U⁻¹‖ =
    ‖adjoint D - op U * (adjoint D * op U⁻¹)‖
  rw [mul_assoc]

theorem commError_gram (small : ‖D‖ ≤ 1) (h : commError D U ≤ ε) :
    commError (adjoint D*D) U ≤ 2*ε := by
  have e := commError_mul ((commError_adjoint D U).le.trans h) h
    ((adjoint.norm_map D).le.trans small) small
  rwa [one_mul,mul_one,← two_mul] at e

open scoped RealInnerProductSpace

theorem norm_gram (D : E →L[ℝ] E) : ‖adjoint D*D‖ = ‖D‖^2 := by
  refine le_antisymm ((norm_mul_le _ _).trans (by rw [adjoint.norm_map,sq])) ?_
  have bound : ‖D‖ ≤ √‖adjoint D*D‖ := by
    apply opNorm_le_bound _ (by positivity)
    intro v
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (norm_nonneg _),← real_inner_self_eq_norm_sq,
      ← D.adjoint_inner_left]
    have h : ‖(adjoint D*D) v‖ ≤ ‖adjoint D*D‖*‖v‖ := (adjoint D*D).le_opNorm _
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  simpa only [Real.sq_sqrt (norm_nonneg _)] using pow_le_pow_left₀ (norm_nonneg _) bound 2

end BGT.Gap.Power.Rotations
