/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontAngleBands

/-! Independently correct the action on each spectral band. -/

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

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}


theorem band_correct (v : commError P.starProjection X ≤ δ) (sm : δ < 1) :
    ∃ U : Rot P, Shadows P.subtypeₗᵢ X U (2*δ) := by
  have p := (commError_nonneg _ _).trans v
  have e := compressed_action v
  have r (x : P) : (1-δ)*‖x‖ ≤ ‖Rotations.compress P (op X) x‖ := by
    have a := (norm_sub_norm_le _ _).trans (e x)
    rw [X.norm_map] at a
    change ‖x‖ - ‖Rotations.compress P (op X) x‖ ≤ δ*‖x‖ at a
    linarith only [a]
  obtain ⟨U,h⟩ := polar _ p sm ((compress_le P _).trans (norm_op X)) r
  refine ⟨U,fun x => ?_⟩
  rw [← sub_add_sub_cancel _ (P.subtypeₗᵢ (Rotations.compress P (op X) x)),two_mul,add_mul]
  refine (norm_add_le _ _).trans (add_le_add (e x) ?_)
  rw [← map_sub,LinearIsometry.norm_map,norm_sub_rev]
  exact ((op U-Rotations.compress P (op X)).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))

theorem band_cos_comm (w : commError (op X) Y ≤ δ) :
    commError (cosOp X) Y ≤ δ := by
  have u := commError_add w ((commError_adjoint (op X) Y).le.trans w)
  rw [cosOp,← reverse_adj,commError_smul,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
  linarith only [u]

theorem band_comm (p : 0 < dR E) (w : commError (op X) Y ≤ δ) (z : Set ℝ) :
    commError (bandSpace X z).starProjection Y ≤ 8*dR E^5*δ := by
  have a := (angle_diag X).cut (band_separation X z) (by positivity) (band_cos_comm w)
  rw [Fintype.card_fin,inv_inv] at a
  refine le_trans a ?_
  unfold dR
  exact le_of_eq (by ring)

end Front
end BGT.Gap.Power.Rotations
