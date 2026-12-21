/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceBounds
public import PowerGap.TraceDisk

/-! Averaging with the first imaginary unit removes the two transverse quaternionic coefficients. -/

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
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

theorem averaged_slice (j : Imaginary J) (st : ∀ x ∈ P, J x ∈ P)
    (f : SliceNorm P M w) (p : 0 ≤ w) :
    SliceNorm P ((1/2:ℝ) • plusConj J M) w := by
  have a := f.on_right j.norm p st
  have l : ‖adjoint J‖ ≤ 1 := (adjoint.norm_map _).le.trans j.norm
  have i := f.add (a.mul l)
  rw [one_mul,mul_one,← mul_assoc] at i
  intro x m
  rw [smul_apply,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  exact (mul_le_mul_of_nonneg_left (i x m) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)

theorem averaged_norm (j : Imaginary J) (M : E →L[ℝ] E) :
    ‖(1/2:ℝ) • plusConj J M‖ ≤ ‖M‖ := by
  have l : ‖adjoint J‖ ≤ 1 := (adjoint.norm_map _).le.trans j.norm
  have a := (norm_mul_le (adjoint J) M).trans
    (mul_le_mul_of_nonneg_right l (norm_nonneg _))
  have b := (norm_mul_le (adjoint J*M) J).trans
    (mul_le_mul a j.norm (norm_nonneg _) (by positivity))
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),plusConj]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl b))
    (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)

theorem plus_fixed (j : Imaginary J) (m : J*M = M*J) :
    plusConj J M = M+M := by
  rw [plusConj,mul_assoc,← m,← mul_assoc,j.gram,one_mul]

theorem plus_reject (j : Imaginary J) (m : M*J = -(J*M)) :
    plusConj J M = 0 := by
  rw [plusConj,mul_assoc,m,mul_neg,← mul_assoc,j.gram,one_mul,add_neg_cancel]

theorem averaged_scale (j : Imaginary J) (m : K*J = -(J*K)) (a b c d : ℝ) :
    (1/2:ℝ) • plusConj J (a • (1:E →L[ℝ] E) + b • J + c • K + d • (J*K)) =
      scaleMatrix J ⟨a,b⟩ := by
  have h (X Y : E →L[ℝ] E) :
      plusConj J (X+Y) = plusConj J X + plusConj J Y := by
    rw [plusConj,plusConj,plusConj,mul_add,add_mul]
    abel
  have v (X : E →L[ℝ] E) (q : ℝ) : plusConj J (q • X) = q • plusConj J X := by
    rw [plusConj,plusConj,mul_smul_comm,smul_mul_assoc,smul_add]
  have anti : J*K*J = -(J*(J*K)) := by rw [mul_assoc,m,mul_neg]
  rw [h,h,h,v,v,v,v,plus_fixed j (show J*1 = 1*J by simp),plus_fixed j rfl,
    plus_reject j m,plus_reject j anti]
  change _ = a • (1:E →L[ℝ] E) + b • J
  module

end Sketch
end BGT.Gap.Power.Rotations
