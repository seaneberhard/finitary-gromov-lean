/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontHarmonicSpace

/-! Finite matrix moments. The crossed term is charged to the right Gram matrix. -/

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


def lg (W : E →L[ℝ] E) := W * adjoint W

def rg (W : E →L[ℝ] E) := adjoint W * W

theorem lg_adjoint (W : E →L[ℝ] E) : adjoint (lg W) = lg W := by
  rw [lg,transpose_mul,adjoint_adjoint]

theorem rg_adjoint (W : E →L[ℝ] E) : adjoint (rg W) = rg W := by
  rw [rg,transpose_mul,adjoint_adjoint]

theorem crossed (W Z : E →L[ℝ] E) :
    ‖vec (W*adjoint Z)‖^2 = ⟪vec (rg W),vec (rg Z)⟫ := by
  rw [vec_square,vec_trace,rg_adjoint,transpose_mul,adjoint_adjoint,rg,rg,
    mul_assoc,← mul_assoc (adjoint W),realTr_comm Z, mul_assoc]

theorem crossed_sum (W Z : E →L[ℝ] E) :
    ‖vec (W*adjoint Z + Z*adjoint W)‖^2 ≤ 4*⟪vec (rg W),vec (rg Z)⟫ := by
  rw [vec_add]
  refine (norm_pair_sq _ _).trans ?_
  rw [crossed,crossed,real_inner_comm (vec (rg Z))]
  linarith

theorem lg_add (W Z : E →L[ℝ] E) :
    lg (W+Z) = lg W+lg Z + (W*adjoint Z+Z*adjoint W) := by
  rw [lg,lg,lg,map_add,add_mul,mul_add,mul_add]
  abel

theorem lg_sub (W Z : E →L[ℝ] E) :
    lg (W-Z) = lg W+lg Z - (W*adjoint Z+Z*adjoint W) := by
  rw [lg,lg,lg,map_sub,sub_mul,mul_sub,mul_sub]
  abel

theorem rg_sum (W Z : E →L[ℝ] E) :
    rg (W+Z)+rg (W-Z) = (rg W+rg Z) + (rg W+rg Z) := by
  simp only [rg,map_add,map_sub,add_mul,mul_add,sub_mul,mul_sub]
  abel


end Front
end BGT.Gap.Power.Rotations
