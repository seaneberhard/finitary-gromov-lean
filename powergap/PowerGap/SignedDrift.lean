/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LinearMixing

/-! Averaging the two signs leaves only the squared displacement. Two independent rotations estimate the norm of the remaining drift. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}

theorem Pool.smul {A W : Type} [AddCommGroup W] [Module ℝ W] (p : Pool A)
    (c : ℝ) (f : A → W) : p.avg (fun a => c • f a) = c • p.avg f := by
  rw [Pool.avg,Pool.avg,Finset.smul_sum]
  exact sum_congr rfl (fun _ _ => smul_comm _ _ _)

theorem defect_sum (X : Rot E) : vector X⁻¹ + vector X = -frame (defect X) := by
  rw [vector_eq,vector_eq,defect_expand,add_comm]
  have vn (M : E →L[ℝ] E) : vec (-M) = -vec M := by
    apply mat_injective
    rw [map_neg,mat_vec,mat_vec]
  simp only [frame,vn,vec_add,smul_neg,smul_add,neg_neg]

theorem coin_vector (X : Rot E) (a : Mark E) :
    fair.avg (fun b => action (a,b) (vector X)) = (-(1/2:ℝ)) • frame (spun (defect X) a.2) := by
  rw [fair_avg,action_vector,action_vector,← defect_action,neg_smul,← smul_neg,← defect_sum]
  simp only [signed,flip,ite_true,Bool.false_eq_true,ite_false,mul_inv_rev,inv_inv,mul_assoc]

theorem drift_formula (X : Rot E) (law : Law E) :
    ((sample law).avg action) (vector X) =
      (-(1/2:ℝ)) • (lawPool law).avg (fun a => frame (spun (defect X) a.2)) := by
  rw [← Pool.apply,sample,Pool.avg_pair]
  simp only [coin_vector,Pool.smul]

theorem Mixes.cross (h : Mixes law r) (X U : Rot E) :
    (lawPool law).avg (fun a =>
      ⟪frame (spun (defect X) U),frame (spun (defect X) a.2)⟫) ≤
        ‖vector X‖^2*‖vector X‖^2+16*r^2 := by
  have b : ‖spun (defect X) U‖ ≤ 4 := by rw [← defect_action]; exact defect_bound _
  have a := h _ _ b (defect_bound X) (defect_symm X)
  rw [spun_tau,defect_trace] at a
  simp only [frame_inner,spun_symm (defect_symm X)]
  exact a

theorem Mixes.drift (h : Mixes law r) (size : ‖vector X‖^2 ≤ 4*r) :
    ‖((sample law).avg action) (vector X)‖^2 ≤ 16*r^2 := by
  have bb (a : Mark E) : ⟪frame (spun (defect X) a.2),
      (lawPool law).avg (fun v => frame (spun (defect X) v.2))⟫ ≤
        ‖vector X‖^2*‖vector X‖^2+16*r^2 := by
    rw [← Pool.right]
    exact h.cross X a.2
  have b := (lawPool law).bound (fun a _ => bb a)
  let F := fun a : Mark E => frame (spun (defect X) a.2)
  have d := ((lawPool law).left F ((lawPool law).avg F)).symm.trans_le b
  rw [real_inner_self_eq_norm_sq] at d
  unfold F at d
  have a := pow_le_pow_left₀ (sq_nonneg _) size 2
  rw [drift_formula,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by norm_num),mul_pow]
  linarith only [a,d,sq_nonneg r]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
