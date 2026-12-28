/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhRenewTransfer

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! The exceptional part of the output is the only contribution. -/

section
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

omit [Fintype Ω] in
theorem keep_marked (a : Aligned b₀ z₀ C) (g : Aligned b₀ z₁ P)
    (v : UnitIndex J K) {j : Option Ω} (hj : j ≠ none) :
    CutGram.compress (clipped (z₀ᶜ ∩ z₁) (colours b₀ J K v)) none j (scalars b₀ x) =
      CutGram.compress (clipped (z₀ᶜ ∩ z₁) (colours b₀ J K v)) none j
        (scalars b₀ ((extra P C).starProjection ∘ x)) := by
  funext y
  simp only [CutGram.compress,LinearMap.coe_mk,AddHom.coe_mk,traceAt]
  congr 1
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  by_cases e : k ∈ z₀ᶜ ∩ z₁
  · have f : b₀ k ∈ extra P C := ⟨g.left _ (mem_inter.mp e).2,
      a.right _ (mem_compl.mp (mem_inter.mp e).1)⟩
    simp only [scalars, Function.update_of_ne (Ne.symm hj), Function.update_self,
      Function.comp_apply,inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr f]
  simp [clipped,gate,e]

theorem output_charge [Nonempty D₀] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (pc : forbidden J K P = P) (cc : forbidden J K C = C)
    (a : Aligned b₀ z₀ C) (g : Aligned b₀ z₁ P)
    (support : ∀ j, x j ∈ Pᗮ)
    (harm : HarmAt b₀ J K (scalars b₀ x) none) (B : Finset (Option Ω)) :
    up (owed b₀ J K z₀ (scalars b₀ x) none) B ≤
      4*(((z₀ᶜ ∩ z₁).card + Fintype.card (Option Ω):ℝ)*(finrank ℝ E:ℝ)⁻¹)^2 *
        (∑ j, ‖(extra P C).starProjection (x j)‖^2)^2 := by
  let W := scalars b₀ ((extra P C).starProjection ∘ x)
  rw [add_mul]
  have p := cut_energy z₀ B W
  dsimp only [W] at p
  rw [scalar_energy] at p
  refine le_trans (transfer_fee s pos (z₀ᶜ ∩ z₁) (fun v => clip_area b₀ s pos v _) ?_ B)
    (mul_le_mul_of_nonneg_left p (by positivity))
  intro j hj B v
  rw [cancel_blocks s (show Aligned b₀ z₀ (forbidden J K C) by rwa [cc]) v none j _ (harm j hj v),cut_neg,
    smaller_trace s (show Aligned b₀ z₁ (forbidden J K P) by rwa [pc]) (by rwa [pc]) z₀ v hj,
    keep_marked a g v hj]

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
