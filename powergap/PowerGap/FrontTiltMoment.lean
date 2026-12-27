/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTiltSplit

/-! A single random conjugate, charged exactly to the decrease in squared length. -/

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


theorem SphereAverage.tilt (h : SphereAverage Q J K a ρ T)
    (V : Rot E) (p : ‖x‖ ≤ 1) (q : ‖y‖ ≤ 1) :
    (∑ X ∈ T, exp (a*⟪x,(V*X*V⁻¹) y⟫)) ≤
      (T.card:ℝ)*exp (a*ρ + a*⟪tilted Q V x,y⟫ +
        a^2/(finrank ℝ Qᗮ:ℝ)*(‖x‖^2-‖tilted Q V x‖^2)) := by
  have n : ‖Qᗮ.starProjection (V.symm x)‖ ≤ 1 :=
    (Qᗮ.norm_starProjection_apply_le _).trans ((V.symm.norm_map _).le.trans p)
  have m := h.2.2 _ (Qᗮ.starProjection_apply_mem _) (V.symm y) n ((V.symm.norm_map _).le.trans q)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left m (exp_pos (a*⟪tilted Q V x,y⟫)).le).trans ?_)
  · rw [Finset.mul_sum]
    apply sum_le_sum
    intro X e
    rw [tilt_test V (h.2.1 X e),mul_add,Real.exp_add]
  rw [mul_left_comm,← Real.exp_add,tilt_energy]
  apply le_of_eq
  congr 2
  ring

end Front
end BGT.Gap.Power.Rotations
