/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontExtCapture

/-! Mobility of an intersection at controlled angles. -/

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


theorem proj_motion (h : commError P.starProjection X ≤ η) (hx : x ∈ P) :
    ‖Pᗮ.starProjection (X x)‖ ≤ η*‖x‖ := by
  have e := ((P.starProjection*op X - op X*P.starProjection).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  change ‖P.starProjection (X x)-X (P.starProjection x)‖ ≤ _ at e
  rw [starProjection_eq_self_iff.mpr hx,norm_sub_rev] at e
  rw [starProjection_orthogonal]
  exact e

theorem proj_off (h : commError P.starProjection X ≤ η) (hx : x ∈ Pᗮ) :
    ‖P.starProjection (X x)‖ ≤ η*‖x‖ := by
  have e := ((P.starProjection*op X - op X*P.starProjection).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  change ‖P.starProjection (X x)-X (P.starProjection x)‖ ≤ _ at e
  rwa [perp_zero hx,map_zero,sub_zero] at e

theorem proj_compare (h : P ≤ C) (x : E) : ‖P.starProjection x‖ ≤ ‖C.starProjection x‖ :=
  (congrArg norm (proj_nested h x)).symm.le.trans (P.norm_starProjection_apply_le _)

theorem AlmostIn.motion (a : AlmostIn P C δ)
    (p₁ : commError P.starProjection X ≤ η) (c₁ : commError C.starProjection X ≤ η)
    (h : x ∈ extra P C) : ‖(extra P C)ᗮ.starProjection (X x)‖ ≤ 4*η*‖x‖ :=
  (a.distance _).trans (by linarith only [proj_motion c₁ (extra_le h),proj_off p₁ (extra_perp h)])


end Front
end BGT.Gap.Power.Rotations
