/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontDoubleMean

/-! Averaging the score over a symmetric ratio of two independent words. -/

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


omit [FiniteDimensional ℝ E] in
theorem ratio_eval (μ : Law E) (W H : Rot E → ℝ) (a : ℝ) :
    ratioMean μ (fun U => 2*(1+a)*(a+W U⁻¹)-2*a-2*H U) =
      2*(1+a)*(a+ratioMean μ W)-2*a-2*ratioMean μ H := by
  have d (w h : Rot E → ℝ) :
      μ.mean (fun U => 2*(1+a)*(a+w U)-2*a-2*h U) =
        2*(1+a)*(a+μ.mean w)-2*a-2*μ.mean h := by
    have s (f g : Rot E → ℝ) : μ.mean (fun U => f U-g U) = μ.mean f-μ.mean g := by
      simp only [Law.mean,smul_sub,sum_sub_distrib]
    have m (c : ℝ) (f : Rot E → ℝ) : μ.mean (fun U => c*f U) = c*μ.mean f := by
      simp only [Law.mean,smul_eq_mul,mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    rw [s,s,m,Law.mean_add,μ.mean_const,μ.mean_const,m]
  rw [← ratio_sym μ W]
  unfold ratioMean
  simp_rw [d]

theorem ratio_exact (μ : Law E) (P : Submodule ℝ E) (C : Finset (Rot E)) :
    ratioMean μ (middleValue P C) =
      2*(1+level P C)*(level P C +
        tau (P.starProjection*squaredMean C*twirl μ P.starProjection)) -
      2*level P C-2*tau (P.starProjection*squaredMean C*twirl μ (squaredMean C*P.starProjection)) := by
  rw [← ratio_trace,← ratio_trace]
  exact ratio_eval μ (fun U => tau (P.starProjection*squaredMean C*carryOp P.starProjection U))
    (fun U => tau (P.starProjection*squaredMean C*carryOp (squaredMean C*P.starProjection) U)) _

end Front
end BGT.Gap.Power.Rotations
