/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontDifference

/-! Stable control of the distance to the extra space using the two original projections. -/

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


theorem AlmostIn.decompose (a : AlmostIn P C δ)
    (vP : v ∈ P) (yC : y ∈ Cᗮ) (e : v+y=x) :
    ‖v‖ + ‖y‖ ≤ 2*(‖P.starProjection x‖ + ‖Cᗮ.starProjection x‖) := by
  subst x
  rw [map_add,map_add,starProjection_eq_self_iff.mpr vP,starProjection_eq_self_iff.mpr yC]
  have u := norm_sub_le (v+P.starProjection y) (P.starProjection y)
  have f := norm_sub_le (Cᗮ.starProjection v+y) (Cᗮ.starProjection v)
  rw [add_sub_cancel_right] at u
  rw [add_sub_cancel_left] at f
  linarith only [u,f,a.outwards _ yC,a.inwards _ vP,
    mul_le_mul_of_nonneg_right a.small (norm_nonneg v),
    mul_le_mul_of_nonneg_right a.small (norm_nonneg y),norm_nonneg v,norm_nonneg y]

theorem proj_nested (h : P ≤ C) (x : E) :
    P.starProjection (C.starProjection x) = P.starProjection x :=
  DFunLike.congr_fun (starProjection_comp_starProjection_of_le h) x

theorem AlmostIn.distance (a : AlmostIn P C δ) (x : E) :
    ‖(extra P C)ᗮ.starProjection x‖ ≤
      2*(‖P.starProjection x‖ + ‖Cᗮ.starProjection x‖) := by
  obtain ⟨v,vP,y,yC,h⟩ := extra_split (proj_mem (extra P C)ᗮ x)
  have u := a.decompose vP yC h
  rw [proj_nested (perp_symmetry extra_perp),proj_nested (orthogonal_le extra_le)] at u
  exact (congrArg norm h).symm.le.trans ((norm_add_le _ _).trans u)


end Front
end BGT.Gap.Power.Rotations
