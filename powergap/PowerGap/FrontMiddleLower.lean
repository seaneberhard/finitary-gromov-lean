/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontMiddleExact

/-! A lower bound for the projected score with a relative loss. -/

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



variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}


theorem middle_algebra {c d u v : ℝ} (h : 0 ≤ a) (l : a ≤ 1) (e : 0 ≤ ε) (p : 0 ≤ δ)
    (s : 1-δ ≤ c) (w : |u-a*c| ≤ 2*ε+2*δ*|a|) (y : |v-a*a| ≤ 2*ε+2*δ*|a|)
    (loss : 16*(δ*a+ε) ≤ d) :
    2*a*(1+a)-d ≤ 2*(1+a)*(a+u)-2*a-2*v := by
  rw [abs_of_nonneg h] at w y
  have z : a-(3*δ*a+2*ε) ≤ u := by
    linarith only [(abs_le.mp w).1,mul_le_mul_of_nonneg_left s h]
  have r := mul_le_mul_of_nonneg_left z (show 0 ≤ 2*(1+a) by positivity)
  have q := mul_le_mul_of_nonneg_right l (show 0 ≤ 3*δ*a+2*ε by positivity)
  linarith only [r,q,e,(abs_le.mp y).2,loss]

theorem TraceFactors.lower (c : TraceFactors μ P δ ε) (h : A₁.Nonempty)
    (e : 0 ≤ ε) (p : 0 ≤ δ)
    (loss : 16*(δ*level P A₁+ε) ≤ b) :
    2*level P A₁*(1+level P A₁)-b ≤ ratioMean μ (middleValue P A₁) := by
  have sm := small_square h
  have s : ‖squaredMean A₁*P.starProjection‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) P.starProjection_norm_le).trans sm)
  have w := c.mix _ _ (square_adj A₁) sm P.starProjection_norm_le
  have y := c.mix _ _ (square_adj A₁) sm s
  rw [tau_comm (squaredMean A₁) P.starProjection] at y
  rw [← level_eq] at w y
  rw [ratio_exact]
  exact middle_algebra (level_nn _ _) (level_le _ h) e p c.tr w y loss

end Front
end BGT.Gap.Power.Rotations
