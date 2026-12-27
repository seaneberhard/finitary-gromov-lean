/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGramProjection

/-! The scalar term is bounded by the original norm and the rank deficiency. -/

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


theorem residual_norm (a : RankError (W-M) r δ) (m : Scaled M)
    (dim : 4*r ≤ finrank ℝ E) (wn : ‖vec W‖ ≤ 1) (small : √(finrank ℝ E:ℝ)*δ ≤ 1) :
    ‖vec M‖ ≤ 6 ∧ ‖M‖ ≤ 6 ∧ ‖W-M‖ ≤ 7 := by
  obtain ⟨Q,Z,k,range,f⟩ := a
  have e := (vec_small f).trans small
  rw [vec_sub,vec_sub,sub_sub,add_comm (vec M),norm_sub_rev] at e
  have u : ‖vec (Z+M)‖ ≤ 2 := by
    rw [vec_add]
    linarith only [e,wn,norm_sub_norm_le (vec Z + vec M) (vec W)]
  have z := low_hs m range (by omega) u
  have b := norm_sub_le (vec (Z+M)) (vec Z)
  rw [vec_add,add_sub_cancel_left] at b
  rw [vec_add] at u
  have ml : ‖vec M‖ ≤ 6 := by linarith only [b,z,u]
  have h := (norm_lt_vec M).trans ml
  have v := (norm_lt_vec W).trans wn
  exact ⟨ml,h,(norm_sub_le _ _).trans (by linarith)⟩


end Front
end BGT.Gap.Power.Rotations
