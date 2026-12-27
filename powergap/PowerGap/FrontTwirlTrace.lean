/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontShieldField

/-! Trace preservation and symmetry of the two-sided average. -/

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


omit [FiniteDimensional ℝ E] in
theorem carry_trace (M : E →L[ℝ] E) (U : Rot E) : tau (carryOp M U) = tau M := by
  rw [carryOp,tau_comm,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

omit [FiniteDimensional ℝ E] in
theorem twirl_trace (M : E →L[ℝ] E) (μ : Law E) : tau (twirl μ M) = tau M := by
  rw [twirl_expand]
  simp only [Law.mean,map_sum,map_smul,carry_trace,← sum_smul,μ.total,one_smul]

theorem carry_sym (h : adjoint M = M) (U : Rot E) :
    adjoint (carryOp M U) = carryOp M U := by
  have e : adjoint (op U) = op U⁻¹ := counit U
  rw [carryOp,← e,transpose_mul,transpose_mul,adjoint_adjoint,h,mul_assoc]

theorem twirl_sym (h : adjoint M = M) (μ : Law E) :
    adjoint (twirl μ M) = twirl μ M := by
  rw [twirl_expand]
  simp only [Law.mean,map_sum,map_smul,carry_sym h]

end Front
end BGT.Gap.Power.Rotations
