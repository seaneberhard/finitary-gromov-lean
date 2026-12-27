/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSphereAverage

/-! Splitting off the deterministic component of a conjugated rotation. -/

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


theorem tilt_coordinate (h : Admissible Q J K X) (x y : E) :
    ⟪x,X y⟫ = ⟪Q.starProjection x,y⟫+⟪Qᗮ.starProjection x,X y⟫ := by
  have w : ⟪Q.starProjection x,X y⟫ = ⟪Q.starProjection x,y⟫ := by
    conv => rhs; rw [← X.inner_map_map,h.fix _ (Q.starProjection_apply_mem _)]
  rw [← w,← inner_add_left,starProjection_add_starProjection_orthogonal]

theorem tilt_test (V : Rot E) (h : Admissible Q J K X) (x y : E) :
    ⟪x,(V*X*V⁻¹) y⟫ =
      ⟪tilted Q V x,y⟫+⟪Qᗮ.starProjection (V.symm x),X (V.symm y)⟫ := by
  change ⟪x,V (X (V.symm y))⟫ = _
  rw [← V.symm.inner_map_map x,V.symm_apply_apply,tilt_coordinate h,tilted_apply,
    ← V.symm.inner_map_map (V _),V.symm_apply_apply]

theorem tilt_energy (Q : Submodule ℝ E) (V : Rot E) (x : E) :
    ‖Qᗮ.starProjection (V.symm x)‖^2 = ‖x‖^2-‖tilted Q V x‖^2 := by
  have g := norm_sq_eq_add_norm_sq_starProjection (V.symm x) Q
  rw [V.symm.norm_map] at g
  rw [tilted_apply,V.norm_map]
  linarith only [g]

theorem tilt_short (Q : Submodule ℝ E) (V : Rot E) (x : E) :
    ‖tilted Q V x‖ ≤ ‖x‖ :=
  ((tilted Q V).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (tilted_bound _ _))

end Front
end BGT.Gap.Power.Rotations
