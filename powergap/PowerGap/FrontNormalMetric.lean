/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNormalSize

/-! Translation invariance of the two distances. -/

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


theorem hs_left_op (X : Rot E) (M : E →L[ℝ] E) : ‖vec (op X*M)‖ = ‖vec M‖ := by
  refine le_antisymm (vec_left_contraction (norm_op _) _) ?_
  have w := vec_left_contraction (norm_op X⁻¹) (op X*M)
  rwa [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul] at w

theorem shift_hs (X Y Z : Rot E) :
    ‖vec (op (Z*X)-op (Z*Y))‖ = ‖vec (op X-op Y)‖ := by
  rw [map_mul,map_mul,← mul_sub,hs_left_op]

theorem relative_hs (X Y : Rot E) : ‖vec (offset (X⁻¹*Y))‖ = ‖vec (op Y-op X)‖ := by
  have h := shift_hs Y X X⁻¹
  rwa [inv_mul_cancel,map_one] at h

end Front
end BGT.Gap.Power.Rotations
