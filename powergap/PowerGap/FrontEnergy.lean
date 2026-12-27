/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwirlEnd
public import PowerGap.ScoreOdds

/-! Energy of the mean after restricting its domain to the large projection. -/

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


def lead (P : Submodule ℝ E) (C : Finset (Rot E)) := rotMean C*P.starProjection
def level (P : Submodule ℝ E) (C : Finset (Rot E)) := ‖frame (lead P C)‖^2

theorem lead_small (P : Submodule ℝ E) (h : A₁.Nonempty) : ‖lead P A₁‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) P.starProjection_norm_le).trans
    (small_rotMean h))

theorem level_nn (P : Submodule ℝ E) (C : Finset (Rot E)) : 0 ≤ level P C := sq_nonneg _

theorem level_le (P : Submodule ℝ E) (h : A₁.Nonempty) : level P A₁ ≤ 1 :=
  (pow_le_pow_left₀ (norm_nonneg _) ((frame_small _).trans (lead_small P h)) 2).trans_eq (one_pow _)

theorem level_eq (P : Submodule ℝ E) (C : Finset (Rot E)) :
    level P C = tau (P.starProjection*squaredMean C) := by
  rw [level,frame_square,lead,transpose_mul,proj_adj,← mul_assoc,tau_comm _ P.starProjection,
    ← mul_assoc,← mul_assoc,proj_sq,squaredMean,mul_assoc]

theorem dot_mean (P : Submodule ℝ E) (C : Finset (Rot E)) (M : E →L[ℝ] E) :
    (𝔼 X ∈ C, ⟪frame (op X*P.starProjection),frame M⟫) =
      ⟪frame (lead P C),frame M⟫ := by
  simpa only [lead,frame_inner,transpose_mul,proj_adj,adj_op_inv] using
    mean_adjoint C P.starProjection M

theorem score_center (P : Submodule ℝ E) (C : Finset (Rot E)) :
    (𝔼 X ∈ C, ⟪frame (op X*P.starProjection),frame (lead P C)⟫) = level P C := by
  rw [dot_mean,level]
  exact real_inner_self_eq_norm_sq (frame (lead P C))

end Front
end BGT.Gap.Power.Rotations
