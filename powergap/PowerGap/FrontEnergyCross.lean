/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontEnergy

/-! Identities for the two cross terms before rounding. -/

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


theorem first_average (P : Submodule ℝ E) (C : Finset (Rot E)) (U X : Rot E) :
    (𝔼 Y ∈ C, ⟪frame (op X*P.starProjection),frame (shifted (lead P C) U (X*U*Y⁻¹))⟫) =
      tau (P.starProjection*carryOp (squaredMean C*P.starProjection) U) := by
  let L := lead P C * op U⁻¹
  rw [← show (𝔼 Y ∈ C, tau (P.starProjection*op U*op Y⁻¹*L)) =
      tau (P.starProjection*carryOp (squaredMean C*P.starProjection) U) by
    rw [mean_adjoint]
    simp only [L,lead,carryOp,squaredMean,mul_assoc]]
  apply expect_congr rfl
  intro Y _
  rw [frame_inner,shifted,transpose_mul,proj_adj,adj_op_inv,map_mul op,map_mul op]
  simp only [L,mul_assoc]
  rw [← mul_assoc (op X⁻¹) (op X),← map_mul op,inv_mul_cancel,map_one,one_mul]

theorem second_average (P : Submodule ℝ E) (C : Finset (Rot E)) (U : Rot E) :
    (𝔼 X ∈ C, 𝔼 Y ∈ C,
      ⟪frame (lead P C),frame (shifted (lead P C) U (X*U*Y⁻¹))⟫) =
      tau (P.starProjection*squaredMean C*carryOp (squaredMean C*P.starProjection) U) := by
  let D := rotMean C
  let N := lead P C
  let L := N * op U⁻¹
  have w (X : Rot E) : (𝔼 Y ∈ C, ⟪frame N,frame (shifted N U (X*U*Y⁻¹))⟫) =
      tau (adjoint N * op X * (op U * adjoint D * L)) := by
    rw [← show (𝔼 Y ∈ C, tau ((adjoint N * op X * op U) * op Y⁻¹ * L)) =
      tau (adjoint N * op X * (op U * adjoint D * L)) by
        rw [mean_adjoint]; simp only [D,mul_assoc]]
    apply expect_congr rfl
    intro Y _
    simp only [shifted,frame_inner,map_mul op,mul_assoc,L]
  change (𝔼 X ∈ C, 𝔼 Y ∈ C, ⟪frame N,frame (shifted N U (X*U*Y⁻¹))⟫) = _
  simp_rw [w]
  rw [mean_linear]
  simp only [squaredMean,carryOp,D,L,N,lead,transpose_mul,proj_adj,mul_assoc]

end Front
end BGT.Gap.Power.Rotations
