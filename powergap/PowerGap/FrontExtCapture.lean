/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontExtDistance

/-! The enlarged exceptional space contains the first one exactly and retains the common bound. -/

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


theorem AlmostIn.merge_away (a : AlmostIn P C δ)
    (hx : x ∈ (mergeSpace P C)ᗮ) : ‖C.starProjection x‖ ≤ 2*δ*‖x‖ := by
  have xp := orthogonal_le (show P ≤ mergeSpace P C from le_sup_left) hx
  have xs := orthogonal_le (show extra P C ≤ mergeSpace P C from le_sup_right) hx
  obtain ⟨v,vP,y,yC,e⟩ := extra_split xs
  have b := a.decompose vP yC e
  rw [perp_zero xp,norm_zero,zero_add] at b
  have yl : ‖y‖ ≤ 2*‖x‖ := by
    linarith only [b,norm_nonneg v,Cᗮ.norm_starProjection_apply_le x]
  have small := (a.outwards _ yC).trans (mul_le_mul_of_nonneg_left yl a.pos)
  have z := perp_zero xp
  rw [← e,map_add,starProjection_eq_self_iff.mpr vP] at z
  rw [← neg_eq_iff_add_eq_zero.mpr z,norm_neg] at small
  refine le_trans ?_ (show δ*(2*‖x‖) ≤ 2*δ*‖x‖ by exact le_of_eq (by ring))
  rw [← e,map_add,perp_zero yC,add_zero]
  rw [← e] at small
  exact (C.norm_starProjection_apply_le v).trans small

theorem AlmostIn.merge_capture (a : AlmostIn P C δ)
    (cap : Captures D id r η δ C) :
    Captures D id r η (3*δ) (mergeSpace P C) := by
  intro L rk f x hx n
  have m := a.merge_away hx
  have u := (L.norm_starProjection_apply_le _).trans m
  have v := (cap.unit rk f (proj_mem Cᗮ x)).trans
    (mul_le_mul_of_nonneg_left (Cᗮ.norm_starProjection_apply_le x) a.pos)
  rw [n,mul_one] at u v
  rw [← starProjection_add_starProjection_orthogonal (K:=C) x,map_add]
  exact (norm_add_le _ _).trans (by linarith only [u,v])


end Front
end BGT.Gap.Power.Rotations
