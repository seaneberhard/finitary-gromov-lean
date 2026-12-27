/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTurnLower

/-! A nested commutator controls its predecessor by cyclicity of the trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

omit [DecidableEq (Rot E)]


theorem comm_pairing (X Y : Rot E) (A : E →L[ℝ] E) :
    realTr (A*(op X*offset (turnComm X Y))) ≤ dR E*commError A Y := by
  have w : op X * offset (turnComm X Y) = op Y⁻¹*op X*op Y-op X := by
    rw [offset,turnComm,mul_sub,mul_one,← map_mul,mul_inv_cancel_left,map_mul,map_mul]
  rw [w,mul_sub,map_sub,← mul_assoc,realTr_comm _ (op Y),← mul_assoc,← mul_assoc,
    ← map_sub,← sub_mul]
  refine (le_abs_self _).trans ((realTr_bound _).trans_eq ?_)
  rw [op_right,commError_as_conjugate,norm_sub_rev]

omit [FiniteDimensional ℝ E] in
theorem error_offset (X Y : Rot E) :
    commError (offset X) Y = commError (op X) Y := by
  rw [commError,offset,sub_mul,mul_sub,one_mul,mul_one,sub_sub_sub_cancel_right]
  rfl

theorem turn_reverse (s : ‖offset X‖ ≤ 1/2) (Y : Rot E) :
    ‖offset (turnComm X Y)‖^2 ≤ 2*dR E * ‖offset (turnComm Y (turnComm X Y))‖ := by
  refine (turn_lower s _).trans ?_
  rw [mul_assoc,turn_norm Y,error_reversed,← error_offset,← commError_adjoint]
  exact mul_le_mul_of_nonneg_left (comm_pairing X Y _) (by norm_num)

end Front
end BGT.Gap.Power.Rotations
