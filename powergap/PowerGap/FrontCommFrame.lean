/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontArcResult

/-! Conjugate the inverse word so the Gram entry represents the desired commutator. -/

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


open scoped commutatorElement

def commFrame (P : Submodule ℝ E) (X U : Rot E) :=
  frame (op ((U⁻¹*X*U)⁻¹)*P.starProjection)

theorem comm_dot [Nontrivial E] (P : Submodule ℝ E) (X U V : Rot E) :
    ⟪commFrame P X U,commFrame P X V⟫ =
      tau (P.starProjection*op ((U⁻¹*X*U)*(V⁻¹*X*V)⁻¹)) := by
  rw [commFrame,commFrame,frame_inner,transpose_mul,proj_adj,adj_op_inv,inv_inv,
    ← mul_assoc,tau_comm _ P.starProjection,← mul_assoc,← mul_assoc,proj_sq,
    mul_assoc,← map_mul]

theorem comm_one [Nontrivial E] (P : Submodule ℝ E) (X U : Rot E) :
    ⟪commFrame P X U,frame (op (1 : Rot E))⟫ =
      tau (P.starProjection*op (U⁻¹*X*U)) := by
  rw [commFrame,frame_inner,transpose_mul,proj_adj,adj_op_inv,inv_inv,map_one,mul_one]

theorem comm_close [Nontrivial E] {U : Rot E}
    (h : commError P.starProjection U ≤ a) (X V : Rot E) :
    |tau (P.starProjection*op ⁅X,U*V⁻¹⁆)-⟪commFrame P X U,commFrame P X V⟫| ≤ a := by
  rw [comm_dot]
  have d : ⁅X,U*V⁻¹⁆ = U*((U⁻¹*X*U)*(V⁻¹*X*V)⁻¹)*U⁻¹ := by
    rw [commutatorElement_def]
    group
  rw [d]
  exact projected_turn h _

end Front
end BGT.Gap.Power.Rotations
