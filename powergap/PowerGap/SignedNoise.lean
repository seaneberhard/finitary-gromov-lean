/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SignedDrift

/-! The square of a product of displacements is a symmetric linear trace test. It does not depend on the sign. -/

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

theorem signed_defect (X : Rot E) (a : Draw E) :
    defect (signed X a) = spun (defect X) a.1.2 := by
  rw [signed,defect_action,flip]
  split
  · rw [defect_inv]
  · rfl

theorem multiply_error (X Y : Rot E) :
    vector (Y*X)-vector Y-vector X = frame ((op Y-1)*(op X-1)) := by
  rw [vector,vector,vector,sub_sub_sub_cancel_right,point,point,point,point,map_one,
    map_mul op,← frame_sub,← frame_sub,← frame_sub,sub_mul,mul_sub,one_mul,mul_one]

theorem noise_value (X Y : Rot E) (a : Draw E) :
    ‖vector (Y*signed X a)-vector Y-action a (vector X)‖^2 =
    tau (defect Y * spun (defect X) a.1.2) := by
  rw [action_vector,multiply_error,frame_square,transpose_mul,mul_assoc,
    ← mul_assoc (adjoint (op Y-1)),defect_right,tau_comm (adjoint (op (signed X a)-1)),
    mul_assoc,← signed_defect X a]
  rfl

theorem Mixes.noise (h : Mixes law r) (size : ‖vector X‖^2 ≤ 4*r) (Y : Rot E) :
    (sample law).avg (fun a =>
      ‖vector (Y*signed X a)-vector Y-action a (vector X)‖^2) ≤
        4*r*‖vector Y‖^2+16*r^2 := by
  have a := h _ _ (defect_bound Y) (defect_bound X) (defect_symm X)
  rw [defect_trace,defect_trace] at a
  simp only [noise_value,sample,Pool.avg_pair,Pool.const]
  exact a.trans (by linarith only [mul_le_mul_of_nonneg_left size (sq_nonneg ‖vector Y‖)])

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
