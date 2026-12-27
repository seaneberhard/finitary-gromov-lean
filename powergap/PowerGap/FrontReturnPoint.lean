/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontReturnApply
public import PowerGap.BridgeMean

/-! Unit vectors for the trace restricted to the large subspace. -/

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


def scaledPoint (P : Submodule ℝ E) (M : E →L[ℝ] E) :=
  ‖frame P.starProjection‖⁻¹ • frame M

theorem scaled_factor (P : Submodule ℝ E) : ‖frame P.starProjection‖^2=tau P.starProjection := by
  rw [frame_square,proj_adj,proj_sq]

theorem scaled_unit (h : 0 < tau P.starProjection) (X : Rot E) :
    ‖scaledPoint P (op X*P.starProjection)‖ = 1 := by
  have d : ‖frame P.starProjection‖ ≠ 0 := fun e => by
    rw [← scaled_factor,e] at h
    norm_num at h
  rw [scaledPoint,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    frame_left,inv_mul_cancel₀ d]

theorem scaled_dot (P : Submodule ℝ E) (M N : E →L[ℝ] E) :
    ⟪scaledPoint P M,scaledPoint P N⟫ =
      (tau P.starProjection)⁻¹*⟪frame M,frame N⟫ := by
  have f {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] (x y : G) (r : ℝ) :
      ⟪r⁻¹ • x,r⁻¹ • y⟫ = (r^2)⁻¹*⟪x,y⟫ := by
    rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,inv_pow]
  rw [← scaled_factor]
  exact f (frame M) (frame N) _

theorem scaled_pair [Nontrivial E] (P : Submodule ℝ E) (X Y : Rot E) :
    ⟪scaledPoint P (op X*P.starProjection),scaledPoint P (op Y*P.starProjection)⟫ =
      (tau P.starProjection)⁻¹*tau (P.starProjection*op (X⁻¹*Y)) := by
  rw [scaled_dot,frame_inner,transpose_mul,proj_adj,adj_op_inv,← mul_assoc,
    tau_comm _ P.starProjection,← mul_assoc,← mul_assoc,proj_sq,mul_assoc,← map_mul]

theorem scaled_square (P : Submodule ℝ E) (D : Finset (Rot E)) :
    ‖scaledPoint P (lead P D)‖^2 = (tau P.starProjection)⁻¹ * level P D := by
  rw [← real_inner_self_eq_norm_sq,scaled_dot,real_inner_self_eq_norm_sq (frame (lead P D))]
  rfl

theorem scaled_mean [Nontrivial E] (P : Submodule ℝ E) (D : Finset (Rot E)) :
    (𝔼 X ∈ D, ⟪scaledPoint P (op X*P.starProjection), scaledPoint P (lead P D)⟫)
      = ‖scaledPoint P (lead P D)‖^2 := by
  simp_rw [scaled_dot]
  rw [← Finset.mul_expect,score_center,scaled_square]

end Front
end BGT.Gap.Power.Rotations
