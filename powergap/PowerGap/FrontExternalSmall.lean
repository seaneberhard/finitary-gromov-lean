/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontExternalMetric

/-! Trading proximity to a scalar for proximity of a relative word to the identity. -/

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


theorem relative_bound (x : ‖frame (op X-M)‖ ≤ a) (w : M*op Z=op Z*M)
    (v : N*op Z=op Z*N)
    (u : ‖N‖ ≤ ‖offset (X⁻¹*(Z⁻¹*X*Z))‖)
    (h : ‖frame (offset (X⁻¹*(Z⁻¹*X*Z))-N)‖ ≤ b) :
    ‖frame (offset (X⁻¹*(Z⁻¹*X*Z)))‖ ≤ b+a*‖offset (X⁻¹*(Z⁻¹*X*Z))‖ := by
  have r : M*N*op Z=op Z*(M*N) := by rw [mul_assoc,v,← mul_assoc,w,mul_assoc]
  rw [← frame_left X,relative_offset]
  refine (external_le X r).trans ?_
  have e : op (Z⁻¹*X*Z)-op X-M*N =
      op X*(offset (X⁻¹*(Z⁻¹*X*Z))-N)+(op X-M)*N := by
    rw [mul_sub,relative_offset,sub_mul]
    abel
  rw [e,frame,vec_add,smul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (frame_left X _).le.trans h
  exact (frame_right_bound _ _).trans (mul_le_mul x u (norm_nonneg _) ((norm_nonneg _).trans x))

theorem relative_small [Nontrivial E] (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q+8 < finrank ℝ E) (small : 10000*dR Q ≤ dR E)
    (p : 0 ≤ a) (u : GoodColumns J K Q (op (X⁻¹*(Z⁻¹*X*Z))) a)
    (x : ‖frame (op X-M)‖ ≤ 1/100) (w : M*op Z=op Z*M)
    (j : J*op Z=op Z*J) (k : K*op Z=op Z*K) :
    ‖frame (offset (X⁻¹*(Z⁻¹*X*Z)))‖ ≤ 9*a+‖offset (X⁻¹*(Z⁻¹*X*Z))‖/25 := by
  obtain ⟨N,l,r,b⟩ := scalar_residual s f dim small p u
  exact (relative_bound x w (l.comm j k) r b).trans
    (by linarith only [norm_nonneg (offset (X⁻¹*(Z⁻¹*X*Z)))])

end Front
end BGT.Gap.Power.Rotations
