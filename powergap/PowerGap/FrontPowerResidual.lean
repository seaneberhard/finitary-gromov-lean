/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGramOrbit

/-! Linearize the change of a positive power under conjugation. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}


def conjugateDiff (X Y : Rot E) := op (Y⁻¹*X*Y)-op X

def turnResidual (X Y : Rot E) (M : E →L[ℝ] E) (j : ℕ) :=
  conjugateDiff (X^j) Y - (j:ℝ) • (op (X^j)*M)

omit [FiniteDimensional ℝ E]

theorem diff_turn (X Y : Rot E) :
    conjugateDiff X Y = op X * offset (turnComm X Y) := by
  rw [conjugateDiff,turnComm,offset,mul_sub,mul_one,← map_mul,mul_inv_cancel_left]

theorem residual_step (X Y : Rot E) (h : conjugateDiff X Y = op X*M) (j : ℕ) :
    turnResidual X Y M (j+1) =
      turnResidual X Y M j * op (Y⁻¹*X*Y) +
      (j:ℝ) • (op (X^j)*(M*op (Y⁻¹*X*Y)-op X*M)) := by
  have e : op (Y⁻¹*X*Y) = op X*M+op X := sub_eq_iff_eq_add.mp h
  have l : Y⁻¹*X^(j+1)*Y = Y⁻¹*X^j*Y*(Y⁻¹*X*Y) := by
    rw [pow_succ];simp only [mul_assoc,mul_inv_cancel_left]
  unfold turnResidual conjugateDiff
  rw [l,pow_succ,map_mul _ (Y⁻¹*X^j*Y),map_mul _ (X^j),Nat.cast_add,Nat.cast_one,
    add_smul,one_smul,sub_mul,sub_mul,smul_mul_assoc,mul_sub,smul_sub]
  simp only [mul_assoc (op (X^j))]
  rw [show op (X^j) * op (Y⁻¹*X*Y) = op (X^j) * (op X*M)+op (X^j)*op X by rw [e,mul_add]]
  abel

theorem residual_single (h : conjugateDiff X Y = op X*M) :
    ‖M*op (Y⁻¹*X*Y)-op X*M‖ ≤ commError M X + ‖M‖^2 := by
  have e : op (Y⁻¹*X*Y) = op X*M+op X := sub_eq_iff_eq_add.mp h
  rw [e,mul_add,add_sub_assoc,add_comm (commError M X),sq]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact (norm_mul_le _ _).trans_eq (by rw [op_left])

end Front
end BGT.Gap.Power.Rotations
