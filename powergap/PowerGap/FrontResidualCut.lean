/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontResidualNorm

/-! After removing a fixed subspace, the matrix error has an almost fixed image orthogonal to that subspace. -/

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


theorem residual_cut (h : RankError (W-M) r δ) (m : Scaled M)
    (dim : 4*r ≤ finrank ℝ E) (wn : ‖vec W‖ ≤ 1) (small : √(finrank ℝ E:ℝ)*δ ≤ 1)
    (field : ∀ X ∈ D, M*op X = op X*M) (move : Fixed D id W η)
    (fixed : Fixed D id P.starProjection η)
    (pos : 0 < g) (ep : 0 ≤ ε) (tiny : δ^2+(finrank ℝ E:ℝ)*g ≤ ε^2) :
    ∃ Q : Submodule ℝ E, Q ≤ Pᗮ ∧ finrank ℝ Q ≤ r ∧
      Fixed D id Q.starProjection ((finrank ℝ E:ℝ)^2*(g⁻¹*(14*(8*η)))) ∧
      ‖Qᗮ.starProjection * (Pᗮ.starProjection * (W-M))‖ ≤ ε := by
  have wf := (residual_norm h m dim wn small).2.2
  refine gram_projection (rank_left h Pᗮ.starProjection_norm_le)
    ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) Pᗮ.starProjection_norm_le).trans wf))
    (fun x => proj_mem Pᗮ ((W-M) x)) ?_ pos ep tiny
  intro X hx
  have f : commError Pᗮ.starProjection X ≤ η := by
    rw [commError,opposite,norm_sub_rev]
    exact fixed _ hx
  have e : commError (W-M) X ≤ η := by
    rw [commError,sub_mul,mul_sub,field X hx,sub_sub_sub_cancel_right]
    exact move _ hx
  exact (commError_mul f e Pᗮ.starProjection_norm_le wf).trans_eq (by ring)


end Front
end BGT.Gap.Power.Rotations
