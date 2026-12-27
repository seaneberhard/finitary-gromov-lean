/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTiltSelect

/-! A product of residual projections and a corresponding sequence of admissible rotations. -/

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


inductive ProjectionPath (D : Finset (Rot E)) (Q : Submodule ℝ E) :
    ℕ → (E →L[ℝ] E) → Prop
  | start : ProjectionPath D Q 0 1
  | step {V : Rot E} {n : ℕ} {A : E →L[ℝ] E} (v : V ∈ D) (w : ProjectionPath D Q n A) :
      ProjectionPath D Q (n+1) (A * tilted Q V)

inductive RotationPath (D : Finset (Rot E)) (Q : Submodule ℝ E) (J K : E →L[ℝ] E) :
    ℕ → Rot E → Prop
  | start : RotationPath D Q J K 0 1
  | step {V : Rot E} {n : ℕ} {U X : Rot E} (v : V ∈ D) (r : Admissible Q J K X)
      (w : RotationPath D Q J K n U) :
      RotationPath D Q J K (n+1) (V*X*V⁻¹ * U)

theorem ProjectionPath.contract (u : ProjectionPath D Q n P₀) : ‖P₀‖ ≤ 1 := by
  induction u with
  | start => exact opNorm_le_bound _ zero_le_one fun z => by simp
  | @step V n A v w ih =>
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (tilted_bound _ _)).trans ih)

theorem ProjectionPath.short (u : ProjectionPath D Q n P₀) (x : E) : ‖P₀ x‖ ≤ ‖x‖ :=
  (P₀.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) u.contract)

end Front
end BGT.Gap.Power.Rotations
