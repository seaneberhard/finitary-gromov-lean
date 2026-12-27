/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTravelMargins

/-! One simultaneous residual projection for a fixed set of conjugators. -/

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

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

variable {W H₀ : Rot E → Rot E → ℝ} {R₀ S₀ : Rot E} {Ω₀ : Type}


theorem tilt_window (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^58260000)
    (D : Finset (Rot E)) (Q : Submodule ℝ E) :
    ∃ n ≤ heightN t 22710000, ∃ P, ProjectionPath D Q n P ∧
      Residual D Q P (tower t 22708000)⁻¹ := by
  have h : 6000001 ≤ t := by omega
  have c := (dim_ceiling big dim).trans (tower_mono h (by decide : 3 ≤ 22708000))
  have l : 1 < tower t 22708000 := lt_of_lt_of_le (by norm_num) (tower_big h _ (by decide))
  apply residual_path D Q (inv_nonneg.mpr (tower_pos _ _).le)
  rw [height_cast,inv_pow,← div_eq_mul_inv,lt_div_iff₀ (pow_pos (tower_pos _ _) _)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right c (sq_nonneg _)) ?_
  rw [← pow_succ']
  exact (pow_lt_pow_right₀ l (by decide : 2+1 < 4)).trans_le
    (tower_raise h (by decide) (by omega))

def ThinInput (t : ℕ) (D : Finset (Rot E)) (Q : Submodule ℝ E) (M : E →L[ℝ] E) : Prop :=
  ‖M‖ ≤ 1 ∧ ‖vec M‖^2 ≤ dR E/10^20 ∧
  ∀ P : E →L[ℝ] E, ‖P‖ ≤ 1 → Residual D Q P (tower t 22708000)⁻¹ →
    ‖P*adjoint M‖ ≤ 1/100000

end Front
end BGT.Gap.Power.Rotations
