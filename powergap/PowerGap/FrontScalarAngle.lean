/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontUniformRank

/-! The full scalar component retains at least half its squared norm on the large complement. -/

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


open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}


open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M H Z O : E →L[ℝ] E} {ε g τ α : ℝ}


theorem left_hs (P : Submodule ℝ E) (M : E →L[ℝ] E) :
    ‖vec (P.starProjection*M)‖ ≤ ‖vec M‖ := by
  have h := first_norm (vec M) P.starProjection
  rw [firstOp,mat_vec] at h
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) P.starProjection_norm_le)

theorem remaining_angle (s : Scaled M) (small : 4*finrank ℝ P ≤ finrank ℝ E) :
    ‖vec M‖^2 ≤ 2*⟪vec (Pᗮ.starProjection*M),vec M⟫ := by
  have h := s.angle (Z:=P.starProjection*M) (fun x => proj_mem P (M x)) small
  have k := mul_le_mul_of_nonneg_right (left_hs P M) (norm_nonneg (vec M))
  have a : Pᗮ.starProjection = 1 - P.starProjection := P.starProjection_orthogonal
  rw [a,sub_mul,one_mul,vec_sub,inner_sub_left,real_inner_self_eq_norm_sq]
  linarith only [h,k,le_abs_self ⟪vec (P.starProjection*M),vec M⟫]

theorem relative_rows (m : Scaled M) (image : ∀ x, Z x ∈ C)
    (dim : √(finrank ℝ C:ℝ) ≤ α*√(finrank ℝ E:ℝ)) (pos : 0 ≤ α) :
    |⟪vec Z,vec M⟫| ≤ ‖vec Z‖*(α*‖vec M‖) := by
  refine (rows_test image M).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_right dim (norm_nonneg _)).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left m.hs pos))


end Front
end BGT.Gap.Power.Rotations
