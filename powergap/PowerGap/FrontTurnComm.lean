/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontQuietStep

/-! Norm identities for the reversed group commutator. -/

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

variable {U₁ U₂ : Rot E} {L₁ L₂ : ℕ} {σ₁ σ₂ : ℝ}


omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]

def turnComm (X Y : Rot E) := X⁻¹*(Y⁻¹*X*Y)

theorem turn_norm (X Y : Rot E) :
    ‖offset (turnComm X Y)‖ = commError (op X) Y := by
  rw [turnComm,relative_norm,commError,← op_left Y,mul_sub,← map_mul,← map_mul,
    ← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,map_mul]

theorem error_reversed (X Y : Rot E) :
    commError (op X) Y = commError (op Y) X := norm_sub_rev _ _

theorem turn_first (X Y : Rot E) : ‖offset (turnComm X Y)‖ ≤ 2*‖offset X‖ := by
  have id : op X*op Y-op Y*op X = offset X*op Y-op Y*offset X := by
    rw [offset,sub_mul,mul_sub,one_mul,mul_one,sub_sub_sub_cancel_right]
  rw [turn_norm,commError,id,two_mul]
  exact (norm_sub_le _ _).trans_eq (by rw [op_left,op_right])

theorem turn_pair (X Y : Rot E) :
    ‖offset (turnComm X Y)‖ ≤ 2*‖offset X‖*‖offset Y‖ := by
  have id : op X*op Y-op Y*op X = offset X*offset Y-offset Y*offset X := by
    rw [offset,offset,sub_mul,mul_sub,one_mul,mul_one,sub_mul,mul_sub,mul_one,one_mul]
    abel
  rw [turn_norm,commError,id,two_mul,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) ?_)
  exact (norm_mul_le _ _).trans_eq (mul_comm _ _)

end Front
end BGT.Gap.Power.Rotations
