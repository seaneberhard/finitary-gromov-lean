/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFrameEstimate

/-! Cancellation of an external conjugation against a commuting operator. -/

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


theorem external_orthogonal (X : Rot E) (w : M*op Z=op Z*M) :
    ⟪frame M,frame (op (Z⁻¹*X*Z)-op X)⟫=0 := by
  have h := congrArg (adjoint (E:=E) (F:=E)) w
  rw [transpose_mul,transpose_mul,reverse_adj] at h
  rw [frame_inner,map_mul op,map_mul op,mul_sub,map_sub,← mul_assoc,← mul_assoc,← h,
    mul_assoc (op Z⁻¹),tau_comm _ (op Z),← mul_assoc,← map_mul,mul_inv_cancel,
    map_one,one_mul,sub_self]

theorem external_le (X : Rot E) (w : M*op Z=op Z*M) :
    ‖frame (op (Z⁻¹*X*Z)-op X)‖ ≤ ‖frame (op (Z⁻¹*X*Z)-op X-M)‖ := by
  rw [frame_sub _ M]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real,real_inner_comm (frame M) _,external_orthogonal X w]
  linarith only [sq_nonneg ‖frame M‖]

omit [FiniteDimensional ℝ E] in
theorem relative_offset (X Y : Rot E) :
    op X*offset (X⁻¹*Y) = op Y-op X := by
  rw [offset,mul_sub,← map_mul, mul_inv_cancel_left,mul_one]

theorem external_gap (X : Rot E) (w : M*op Z=op Z*M) :
    ‖frame (offset (X⁻¹*(Z⁻¹*X*Z)))‖ ≤ 2*‖frame (op X-M)‖ := by
  have c : op (Z⁻¹*X*Z)-M=op Z⁻¹*(op X-M)*op Z := by
    rw [mul_sub,sub_mul,map_mul op,map_mul op,mul_assoc (op Z⁻¹) M,w,← mul_assoc,
      ← map_mul op Z⁻¹ Z,inv_mul_cancel,map_one,one_mul]
  rw [← frame_left X,relative_offset,frame_sub]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (frame M) _).trans ?_
  rw [norm_sub_rev (frame M),← frame_sub, c,frame_right,frame_left,frame_sub,two_mul]

end Front
end BGT.Gap.Power.Rotations
