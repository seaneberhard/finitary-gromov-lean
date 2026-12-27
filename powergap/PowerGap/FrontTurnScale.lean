/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBallWord

/-! Two consecutive commutators square a common upper bound on displacement. -/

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


omit [FiniteDimensional ℝ E] in
theorem turn_scale (x : ‖offset X‖ ≤ a/2) (y : ‖offset Y‖ ≤ a/2) :
    ‖offset (turnComm X Y)‖ ≤ a^2/2 := by
  have p := (norm_nonneg _).trans x
  refine (turn_pair X Y).trans ((mul_le_mul (mul_le_mul_of_nonneg_left x (by norm_num)) y
    (norm_nonneg _) (by positivity)).trans_eq ?_)
  ring

theorem turn_recover (x : ‖offset X‖ ≤ 1/2) (y : ‖offset Y‖ ≤ 1/2)
    (C : ℝ) (h : 2*dR E ≤ C) (p : 1 ≤ C) :
    (‖offset (turnComm X Y)‖/C)^4 ≤
      ‖offset (turnComm (turnComm X Y) (turnComm Y (turnComm X Y)))‖/C := by
  have cp : 0 < C := by linarith only [p]
  have w {a b : ℝ} (e : a^2 ≤ 2*dR E * b) (q : 0 ≤ b) : (a/C)^2 ≤ b/C := by
    rw [div_pow,sq C,← div_div,div_le_div_iff_of_pos_right cp,div_le_iff₀ cp,mul_comm b]
    exact e.trans (mul_le_mul_of_nonneg_right h q)
  rw [show (4:ℕ) = 2*2 by decide,pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) (w (turn_reverse x Y) (norm_nonneg _)) 2).trans
    (w (turn_reverse y _) (norm_nonneg _))

end Front
end BGT.Gap.Power.Rotations
