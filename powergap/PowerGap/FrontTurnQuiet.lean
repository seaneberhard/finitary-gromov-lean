/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTurning

/-! Combine quietness on the common subspace with one rotated record. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}


open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}


variable {R : Finset (Rot E)} {ε : ℝ}


omit [DecidableEq (Rot E)] in
theorem quiet_pair (hx : ∀ v ∈ C, ‖X v-v‖ ≤ ε*‖v‖)
    (hy : ∀ v ∈ C, ‖Y v-v‖ ≤ ε*‖v‖) (p : 0 ≤ ε) :
    ‖(op X-op Y)*C.starProjection‖ ≤ 2*ε := by
  refine opNorm_le_bound _ (by positivity) (fun v => ?_)
  let w := C.starProjection v
  change ‖X w-Y w‖ ≤ _
  rw [← sub_sub_sub_cancel_right (X w) (Y w) w]
  have h := proj_mem C v
  exact (norm_sub_le _ _).trans ((add_le_add (hx w h) (hy w h)).trans (by
    rw [← two_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (C.norm_starProjection_apply_le _) (by positivity)))

omit [DecidableEq (Rot E)] in
theorem end_record (r : ‖W-W*M‖ ≤ δ) (q : ‖W*C.starProjection‖ ≤ ε) :
    ‖W-W*(M*Cᗮ.starProjection)‖ ≤ δ+ε := by
  have e : W-W*(M*Cᗮ.starProjection) = (W-W*M)*Cᗮ.starProjection + W*C.starProjection := by
    rw [sub_mul,← mul_assoc,show Cᗮ.starProjection = 1-C.starProjection from
      C.starProjection_orthogonal, mul_sub W 1,mul_one]
    abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) Cᗮ.starProjection_norm_le).trans r)) q)

end Front
end BGT.Gap.Power.Rotations
