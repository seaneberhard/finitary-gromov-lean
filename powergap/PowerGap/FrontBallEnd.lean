/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBallStart

/-! A fixed operator-norm ball commutes exponentially well with the separated family. -/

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

variable {U₁ U₂ : Rot E} {L₁ L₂ : ℕ} {σ₁ σ₂ : ℝ}


theorem FieldDesign.quiet_ball (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (h : Z ∈ T)
    (x : X ∈ (relatives s B)^reachNear t η) (u : ‖offset X‖ ≤ 1/8) :
    commError (op X) Z ≤ (tower t 22718000)⁻¹ := by
  obtain ⟨q,k⟩ := near_span z.big η
  have cert := m.ball_start z h k q
  obtain ⟨f,g⟩ := cert.initial (rel_one z.ne) (relatives_inv s B) x
  have l : ‖offset (turnComm X Z)‖ ≤ 1/4 :=
    (turn_first X Z).trans (by linarith only [u])
  have tp := z.big
  have r : (2:ℝ) ≤ tower t 22722000 :=
    le_trans (by norm_num) (tower_big (by omega) _ (by decide))
  have o := (inv_pos.mpr (tower_pos t 22724000)).le
  have w := mul_le_mul_of_nonneg_right r o
  have y := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) o
  have a := m.near_both z f y w l le_rfl
  have b := m.near_both z g y w ((shifted_size _ _).le.trans l) le_rfl
  have v := (pulse_ranks z.big z.high.le m.rank).1
  have d : (1:ℝ) ≤ finrank ℝ E := by exact_mod_cast (show 1 ≤ finrank ℝ E by omega)
  have i := turn_control z.units m.field (by omega) (inv_pos.mpr (tower_pos _ _)).le
    (by positivity) a b (m.quiet Z h) (word_central z.left (m.words h))
    (word_central z.right (m.words h))
  have j := turn_reverse (u.trans (by norm_num)) Z
  rw [turn_norm Z,error_reversed Z,turn_norm] at j
  exact le_of_sq_le_sq (j.trans ((mul_le_mul_of_nonneg_left i
    (mul_nonneg (by norm_num) (dR_nonneg _))).trans
      (fixed_ball_margin z.big z.dim d z.large))) (inv_pos.mpr (tower_pos _ _)).le

end Front
end BGT.Gap.Power.Rotations
