/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandPinches

/-! A reflection has twice the commutator norm of the corresponding orthogonal projection. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

theorem refl_def (P : Submodule ℝ E) :
    op P.reflection = P.starProjection+P.starProjection-1 := by
  ext x
  rw [op_apply,reflection_apply,sub_apply,add_apply,one_apply_eq_self,two_smul]

theorem refl_involution (P : Submodule ℝ E) :
    P.reflection * P.reflection = 1 := by
  exact eq_inv_iff_mul_eq_one.mp (show P.reflection = P.reflection⁻¹ from reflection_inv.symm)

theorem refl_commutes (h : P.starProjection*Q.starProjection = Q.starProjection*P.starProjection) :
    op P.reflection*op Q.reflection = op Q.reflection*op P.reflection := by
  rw [refl_def,refl_def]
  simp only [add_mul,mul_add,mul_sub,sub_mul,one_mul,mul_one,h]
  abel

theorem refl_disp (P : Submodule ℝ E) (A : E →L[ℝ] E) :
    commError A P.reflection = 2*‖A*P.starProjection-P.starProjection*A‖ := by
  rw [commError,refl_def]
  have e : A*(P.starProjection+P.starProjection-1)-(P.starProjection+P.starProjection-1)*A =
      (2:ℝ) • (A*P.starProjection-P.starProjection*A) := by
    simp only [add_mul,mul_add,mul_sub,sub_mul,one_mul,mul_one,two_smul]
    abel
  rw [e,norm_smul,Real.norm_of_nonneg (by norm_num)]

theorem refl_fixed (h : A*op P.reflection = op P.reflection*A) :
    A*P.starProjection = P.starProjection*A := by
  have e := refl_disp P A
  rw [commError,h,sub_self,norm_zero] at e
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith only [e]))

theorem refl_estimate (small : commError P.starProjection U ≤ δ) :
    commError (op U) P.reflection ≤ 2*δ := by
  rw [refl_disp,norm_sub_rev]
  exact mul_le_mul_of_nonneg_left small (by norm_num)

end Sketch
end BGT.Gap.Power.Rotations
