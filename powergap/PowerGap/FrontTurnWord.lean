/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTurnReverse

/-! Length and conjugation identities for the nested commutator argument. -/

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


omit [FiniteDimensional ℝ E]

theorem turn_word (sym : D⁻¹ = D) (x : X ∈ D^n) (y : Y ∈ D^k) :
    turnComm X Y ∈ D^(2*n+2*k) := by
  rw [turnComm,show 2*n+2*k = n+(k+n+k) by omega,pow_add,pow_add,pow_add]
  exact mul_mem_mul (word_inv sym x) (mul_mem_mul (mul_mem_mul (word_inv sym y) x) y)

theorem inner_word (sym : D⁻¹ = D) (x : X ∈ D^n) (y : Y ∈ D^k) :
    X*Y*X⁻¹ ∈ D^(k+2*n) := by
  rw [show k+2*n = n+k+n by omega,pow_add,pow_add]
  exact mul_mem_mul (mul_mem_mul x y) (word_inv sym x)

omit [DecidableEq (Rot E)]

theorem inner_offset (X Y : Rot E) : ‖offset (X*Y*X⁻¹)‖ = ‖offset Y‖ := by
  have h : offset (X*Y*X⁻¹) = op X*offset Y*op X⁻¹ := by
    rw [offset,offset,mul_sub,mul_one,sub_mul,← map_mul,← map_mul,← map_mul,mul_inv_cancel,map_one]
  rw [h,op_right,op_left]

theorem inner_error (X Y Z : Rot E) :
    commError (op (X⁻¹*Y*X)) Z = commError (op Y) (X*Z*X⁻¹) := by
  rw [← turn_norm,← turn_norm,← inner_offset X,turnComm,turnComm]
  simp only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]

end Front
end BGT.Gap.Power.Rotations
