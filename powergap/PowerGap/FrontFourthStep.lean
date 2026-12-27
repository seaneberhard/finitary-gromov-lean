/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFourthAlgebra

/-! A deterministic two-sign inequality with two accumulated Gram matrices. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}


def potential (W Z T : E →L[ℝ] E) : ℝ :=
  ‖vec (lg T + W)‖^2 + 2*‖vec Z‖^2 + 4*⟪vec Z,vec (rg T)⟫

omit [FiniteDimensional ℝ E] in
theorem sign_square (x y : F) : ‖x+y‖^2+‖x-y‖^2 = 2*(‖x‖^2+‖y‖^2) := by
  rw [norm_add_sq_real,norm_sub_sq_real]
  ring

theorem left_step (W Z T : E →L[ℝ] E) :
    ‖vec (lg (T+Z) + W)‖^2 + ‖vec (lg (T-Z) + W)‖^2 ≤
      2*‖vec (lg T + (lg Z + W))‖^2 + 8*⟪vec (rg Z),vec (rg T)⟫ := by
  rw [lg_add,lg_sub,add_right_comm _ (T*adjoint Z+Z*adjoint T),
    sub_add_eq_add_sub,add_assoc (lg T) (lg Z),vec_add _ (T*adjoint Z+Z*adjoint T),
    vec_sub,sign_square,real_inner_comm (vec (rg T)) (vec (rg Z))]
  linarith only [crossed_sum T Z]

theorem right_step (W Z T : E →L[ℝ] E) :
    ⟪vec W,vec (rg (T+Z))⟫ + ⟪vec W,vec (rg (T-Z))⟫ =
       2*(⟪vec W,vec (rg T)⟫+⟪vec W,vec (rg Z)⟫) := by
  have h := congrArg (fun X => ⟪vec W,vec X⟫) (rg_sum T Z)
  simp only [vec_add,inner_add_right] at h
  rw [two_mul]
  exact h

theorem potential_step (W M Z T : E →L[ℝ] E) :
    potential W M (T+Z) + potential W M (T-Z) ≤
      2*potential (lg Z+W) (rg Z+M) T := by
  unfold potential
  rw [vec_add (rg Z) M,norm_add_sq_real,inner_add_left,real_inner_comm (vec M) (vec (rg Z))]
  linarith only [left_step W Z T,right_step M Z T,sq_nonneg ‖vec (rg Z)‖]


end Front
end BGT.Gap.Power.Rotations
