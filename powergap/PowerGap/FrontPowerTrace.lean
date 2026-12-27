/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontResidualTrace

/-! An upper bound on all the positive-power correlations up to the dimension squared. -/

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


theorem turn_correlation (h : conjugateDiff X Y = op X*M) (lo : 0 < j)
    (hi : j ≤ (finrank ℝ E)^2) (x : commError M X ≤ ε) (y : commError M Y ≤ ε) :
    |realTr (adjoint M * (op (X^j)*M))| ≤
      dR E*ε + dR E*‖M‖*(dR E)^2*(ε+‖M‖^2) := by
  have d := dR_nonneg E
  have jp : 1 ≤ (j:ℝ) := by exact_mod_cast lo
  have l : (j:ℝ) ≤ (dR E)^2 := by unfold dR;exact_mod_cast hi
  have g := residual_trace h j
  rw [turnResidual,mul_sub,mul_smul_comm,map_sub,map_smul,smul_eq_mul] at g
  have a := diff_trace (X^j) Y M
  have c := (abs_le.mp g)
  have e := abs_le.mp (a.trans (mul_le_mul_of_nonneg_left y d))
  have r := mul_le_mul_of_nonneg_left
    (mul_le_mul l (add_le_add_left x (‖M‖^2)) (add_nonneg (commError_nonneg _ _) (sq_nonneg _))
      (sq_nonneg _)) (mul_nonneg d (norm_nonneg M))
  have w := mul_le_mul_of_nonneg_right (show 0 ≤ (j:ℝ) - 1 by linarith only [jp])
    (mul_nonneg d ((commError_nonneg _ _).trans y))
  have z := mul_le_mul_of_nonneg_left r (Nat.cast_nonneg j)
  apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ) by positivity)
  rw [show (j:ℝ) * |realTr (adjoint M * (op (X^j)*M))| =
      |(j:ℝ)*realTr (adjoint M * (op (X^j)*M))| by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j)]]
  exact abs_le.mpr ⟨by linarith only [z,w,c.2,e.1],by linarith only [z,w,c.1,e.2]⟩

theorem turn_collision (h : conjugateDiff X Y = op X*M)
    (x : commError M X ≤ ε) (y : commError M Y ≤ ε) :
    ‖M‖^2 ≤ (dR E^2+1)*(dR E*ε + dR E*‖M‖*dR E^2*(ε+‖M‖^2)) := by
  have d := dR_nonneg E
  have r := (commError_nonneg _ _).trans y
  exact orbit_collision X M (by positivity) (fun _ l u => turn_correlation h l u x y)

end Front
end BGT.Gap.Power.Rotations
