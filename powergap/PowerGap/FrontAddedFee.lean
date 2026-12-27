/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSmallerTrace

/-! The harmonic term in the weighted recursion costs only the added rank. -/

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


open Submodule InnerProductSpace ContinuousLinearMap CutGram
variable [FiniteDimensional ℝ E] {P C : Submodule ℝ E}
  {J K : E →L[ℝ] E} {Ω D₀ : Type} [Fintype Ω] [DecidableEq Ω] [Fintype D₀] [DecidableEq D₀]
  {b₀ : OrthonormalBasis D₀ ℝ E} {z₀ z₁ : Finset D₀} {x : (Ω → D₀) → E}


theorem supported_fee [Nonempty D₀] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (a : Aligned b₀ z₀ (forbidden J K C)) (g : Aligned b₀ z₁ (forbidden J K P))
    (support : ∀ j, x j ∈ (forbidden J K P)ᗮ)
    (harm : HarmAt b₀ J K (scalars b₀ x) none) :
    Fee b₀ J K z₀ (scalars b₀ x) none
      (4*(((z₀ᶜ ∩ z₁).card + Fintype.card (Option Ω):ℝ)*(finrank ℝ E:ℝ)⁻¹)^2) := by
  rw [add_mul]
  refine clip_fee s pos (z₀ᶜ ∩ z₁) (fun v => clip_area b₀ s pos v _) ?_
  intro j hj B v
  rw [cancel_blocks s a v none j _ (harm j hj v),cut_neg,smaller_trace s g support z₀ v hj]

end Front
end BGT.Gap.Power.Rotations
