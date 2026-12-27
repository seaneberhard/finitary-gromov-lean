/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTurnEnd

/-! Letters in a common cell already agree on the bad part of a rotated probe. -/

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


variable {Z : Rot E}

theorem Turning.rotated (h : Turning t p q D R C δ)
    (rk : 2*finrank ℝ P ≤ finrank ℝ E) (f : Fixed D id P.starProjection δ)
    (w : Z ∈ D^q) (x : X ∈ R) (y : Y ∈ R) (v : E) (hv : v ∈ P) :
    ‖((X*Z)⁻¹*(Y*Z)) v-v‖ ≤ 14*(tower t 22830000)⁻¹*‖v‖ := by
  have c : commError P.starProjection Z ≤ (tower t 22830000)⁻¹ := by
    rw [commError_as_conjugate]
    exact (stable_word f w).trans h.budget
  have a := proj_motion c hv
  have b := quiet_pair (h.free _ rk f _ y) (h.free _ rk f _ x)
    (show 0 ≤ 5*(tower t 22830000)⁻¹ from mul_nonneg (by norm_num)
      (inv_nonneg.mpr (tower_pos _ _).le))
  let W := op Y-op X
  have g : ‖W‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (norm_op _) (norm_op _)).trans_eq (by norm_num))
  have s := ((W*P.starProjection).le_opNorm (Z v)).trans
    (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  rw [Z.norm_map] at s
  have l := (W.le_opNorm (Pᗮ.starProjection (Z v))).trans
    (mul_le_mul g a (norm_nonneg _) (by norm_num))
  rw [← (X*Z).norm_map,map_sub]
  change ‖(X*Z) ((X*Z).symm ((Y*Z) v))-(X*Z) v‖ ≤ _
  rw [LinearIsometryEquiv.apply_symm_apply]
  change ‖W (Z v)‖ ≤ _
  rw [← starProjection_add_starProjection_orthogonal (K:=P) (Z v),map_add]
  exact (norm_add_le _ _).trans ((add_le_add s l).trans (by
    have z := mul_nonneg (inv_nonneg.mpr (tower_pos t 22830000).le) (norm_nonneg v)
    linarith only [z]))

end Front
end BGT.Gap.Power.Rotations
