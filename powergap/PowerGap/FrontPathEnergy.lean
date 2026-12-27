/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPathAverage

/-! A new residual projection pays for its effect by the loss of Hilbert–Schmidt energy. -/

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


theorem adjoint_tilt (Q : Submodule ℝ E) (V : Rot E) :
    adjoint (tilted Q V) = tilted Q V := by
  rw [tilted,transpose_mul,transpose_mul,proj_adj,reverse_adj,reverse_adj,inv_inv,mul_assoc]

theorem split_tilt (Q : Submodule ℝ E) (V : Rot E) :
    tilted Q V + tilted Qᗮ V = 1 := by
  ext x
  rw [add_apply,tilted_apply,tilted_apply,← map_add,starProjection_add_starProjection_orthogonal,
    V.apply_symm_apply]
  rfl

theorem path_energy (Q : Submodule ℝ E) (M : E →L[ℝ] E) (V : Rot E) :
    ‖vec (M * tilted Q V)‖^2 + ‖vec (M * tilted Qᗮ V)‖^2 = ‖vec M‖^2 := by
  rw [← vec_adjoint (M * tilted Q V),← vec_adjoint (M * tilted Qᗮ V),
    transpose_mul,transpose_mul,adjoint_tilt,adjoint_tilt,
    ← tilted_test,← tilted_test,← inner_add_right (𝕜:=ℝ) (vec (adjoint M)),← vec_add,← add_mul,
    split_tilt,one_mul,real_inner_self_eq_norm_sq,vec_adjoint]

end Front
end BGT.Gap.Power.Rotations
