/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPowerResidual

/-! The quadratic error and a cyclic trace estimate for powers. -/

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


omit [FiniteDimensional ℝ E] in
theorem turn_residual_norm (h : conjugateDiff X Y = op X*M) (j : ℕ) :
    ‖turnResidual X Y M j‖ ≤ (j:ℝ)^2 * (commError M X + ‖M‖^2) := by
  induction j with
  | zero => simp [turnResidual,conjugateDiff]
  | succ j ih =>
    rw [residual_step _ _ h]
    refine (norm_add_le _ _).trans ?_
    rw [op_right,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _),op_left,
      Nat.cast_add,Nat.cast_one]
    refine (add_le_add ih (mul_le_mul_of_nonneg_left (residual_single h)
      (Nat.cast_nonneg j))).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) j])
      (add_nonneg (commError_nonneg _ _) (sq_nonneg _))

theorem diff_trace (X Y : Rot E) (M : E →L[ℝ] E) :
    |realTr (adjoint M * conjugateDiff X Y)| ≤ dR E * commError M Y := by
  rw [diff_turn,← commError_adjoint]
  refine abs_le.mpr ⟨?_,comm_pairing X Y _⟩
  have c := comm_pairing X Y (-adjoint M)
  rw [neg_mul,map_neg,commError_neg] at c
  exact neg_le.mp c

theorem residual_trace (h : conjugateDiff X Y = op X*M) (j : ℕ) :
    |realTr (adjoint M * turnResidual X Y M j)| ≤
      dR E * (‖M‖ * ((j:ℝ)^2 * (commError M X + ‖M‖^2))) := by
  refine (realTr_bound _).trans (mul_le_mul_of_nonneg_left
    ((norm_mul_le _ _).trans ?_) (dR_nonneg _))
  rw [adjoint.norm_map]
  exact mul_le_mul_of_nonneg_left (turn_residual_norm h _) (norm_nonneg _)

end Front
end BGT.Gap.Power.Rotations
