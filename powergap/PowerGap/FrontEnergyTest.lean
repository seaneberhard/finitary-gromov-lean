/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontEnergyCross

/-! The projected pair score and its exact expectation at a fixed rotation. -/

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


theorem carry_flip (P : Submodule ℝ E) (U : Rot E) (s : adjoint M = M) :
    tau (P.starProjection*carryOp (M*P.starProjection) U) =
      tau (P.starProjection*M*carryOp P.starProjection U⁻¹) := by
  rw [← tau_adj,transpose_mul,proj_adj,carryOp,transpose_mul,transpose_mul,transpose_mul,
    adj_op_inv,adj_op_inv,inv_inv,proj_adj,s,carryOp,inv_inv]
  simp only [mul_assoc]
  rw [tau_comm (op U)]
  simp only [mul_assoc]

def prediction (P : Submodule ℝ E) (C : Finset (Rot E)) (U Z X : Rot E) :=
  2*(1+level P C)*(⟪frame (op X*P.starProjection),frame (lead P C)⟫ +
    ⟪frame (op X*P.starProjection),frame (shifted (lead P C) U Z)⟫) -
    2*level P C-2*⟪frame (lead P C),frame (shifted (lead P C) U Z)⟫

def forecast (P : Submodule ℝ E) (C : Finset (Rot E)) (U : Rot E) (p : Rot E × Rot E) :=
  prediction P C U (p.1*U*p.2⁻¹) p.1

def middleValue (P : Submodule ℝ E) (C : Finset (Rot E)) (U : Rot E) :=
  2*(1+level P C)*(level P C +
    tau (P.starProjection*squaredMean C*carryOp P.starProjection U⁻¹)) -
    2*level P C-2*tau (P.starProjection*squaredMean C*carryOp (squaredMean C*P.starProjection) U)

theorem forecast_exact (P : Submodule ℝ E) (h : A₁.Nonempty) (U : Rot E) :
    (𝔼 p ∈ A₁ ×ˢ A₁, forecast P A₁ U p) = middleValue P A₁ U := by
  rw [expect_product]
  simp only [forecast,prediction,expect_sub_distrib,← mul_expect,expect_add_distrib,
    expect_const h,first_average,score_center,second_average,middleValue,carry_flip P U (square_adj A₁)]

end Front
end BGT.Gap.Power.Rotations
