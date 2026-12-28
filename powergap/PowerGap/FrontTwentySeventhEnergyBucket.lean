/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhTwirlEnd
public import PowerGap.ScoreOdds

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Energy of the mean after restricting its domain to the large projection. -/

section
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

end

/-! Identities for the two cross terms before rounding. -/

section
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

end

/-! The projected pair score and its exact expectation at a fixed rotation. -/

section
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

end

/-! Symmetric ratio sampling and a maximizing sample in the support. -/

section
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

omit [FiniteDimensional ℝ E]

def ratioMean (μ : Law E) (f : Rot E → ℝ) :=
  μ.mean fun R => μ.mean fun S => f (R*S⁻¹)

theorem ratio_sym (μ : Law E) (f : Rot E → ℝ) :
    ratioMean μ (fun X => f X⁻¹)=ratioMean μ f := by
  simp only [ratioMean,Law.mean,mul_inv_rev,inv_inv,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem ratio_trace (μ : Law E) (M N : E →L[ℝ] E) :
    ratioMean μ (fun U => tau (M*carryOp N U)) = tau (M*twirl μ N) := by
  rw [twirl_expand]
  simp only [ratioMean,Law.mean,Finset.mul_sum,mul_smul_comm,map_sum,map_smul]

theorem max_mark (μ : Law E) (f : Rot E → ℝ) :
    ∃ i ∈ μ.atoms, μ.mean f ≤ f i.2 := by
  have a : μ.atoms.Nonempty := by
    by_contra! e
    have q := μ.total
    rw [e,sum_empty] at q
    exact zero_ne_one q
  obtain ⟨i,u,p⟩ := exists_max_image μ.atoms (fun i => f i.2) a
  refine ⟨i,u,?_⟩
  rw [← μ.mean_const (f i.2),Law.mean,Law.mean]
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (p j hj) (μ.pos j hj)

theorem max_pair (μ : Law E) (f : Rot E → ℝ) :
    ∃ i ∈ μ.atoms, ∃ j ∈ μ.atoms, ratioMean μ f ≤ f (i.2*j.2⁻¹) := by
  obtain ⟨i,u,e⟩ := max_mark μ (fun R => μ.mean fun S => f (R*S⁻¹))
  obtain ⟨j,v,r⟩ := max_mark μ (fun S => f (i.2*S⁻¹))
  exact ⟨i,u,j,v,e.trans r⟩

end

/-! Averaging the score over a symmetric ratio of two independent words. -/

section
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

end

/-! A lower bound for the projected score with a relative loss. -/

section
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

theorem middle_algebra {c d u v : ℝ} (h : 0 ≤ a) (l : a ≤ 1) (e : 0 ≤ ε) (p : 0 ≤ δ)
    (s : 1-δ ≤ c) (w : |u-a*c| ≤ 2*ε+2*δ*|a|) (y : |v-a*a| ≤ 2*ε+2*δ*|a|)
    (loss : 16*(δ*a+ε) ≤ d) :
    2*a*(1+a)-d ≤ 2*(1+a)*(a+u)-2*a-2*v := by
  rw [abs_of_nonneg h] at w y
  have z : a-(3*δ*a+2*ε) ≤ u := by
    linarith only [(abs_le.mp w).1,mul_le_mul_of_nonneg_left s h]
  have r := mul_le_mul_of_nonneg_left z (show 0 ≤ 2*(1+a) by positivity)
  have q := mul_le_mul_of_nonneg_right l (show 0 ≤ 3*δ*a+2*ε by positivity)
  linarith only [r,q,e,(abs_le.mp y).2,loss]

theorem TraceFactors.lower (c : TraceFactors μ P δ ε) (h : A₁.Nonempty)
    (e : 0 ≤ ε) (p : 0 ≤ δ)
    (loss : 16*(δ*level P A₁+ε) ≤ b) :
    2*level P A₁*(1+level P A₁)-b ≤ ratioMean μ (middleValue P A₁) := by
  have sm := small_square h
  have s : ‖squaredMean A₁*P.starProjection‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) P.starProjection_norm_le).trans sm)
  have w := c.mix _ _ (square_adj A₁) sm P.starProjection_norm_le
  have y := c.mix _ _ (square_adj A₁) sm s
  rw [tau_comm (squaredMean A₁) P.starProjection] at y
  rw [← level_eq] at w y
  rw [ratio_exact]
  exact middle_algebra (level_nn _ _) (level_le _ h) e p c.tr w y loss

end

/-! The middle rotation can be taken from a controlled range of ordinary words. -/

section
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

open scoped BigOperators

omit [FiniteDimensional ℝ E] in
theorem ratio_word (big : 120000000 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (x : X ∈ D^(heightN t 90000*n*q)) (y : Y ∈ D^(heightN t 90000*n*q)) :
    X*Y⁻¹ ∈ D^(heightN t 230000*n*q) := by
  have h := height_factor big (le_refl (heightN t 90000)) (by decide)
    (by decide : 90000 < 230000) (by decide : 2 ≤ 80000)
  refine pow_subset_pow_right one
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)) ?_
  rw [two_mul,add_mul,add_mul,pow_add]
  exact mul_mem_mul x (word_inv sym y)

theorem middle_choice (big : 120000000 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (w : LawWords μ D (heightN t 90000*n*q))
    (c : TraceFactors μ P δ ε) (h : A₁.Nonempty)
    (e : 0 ≤ ε) (p : 0 ≤ δ) (loss : 16*(δ*level P A₁+ε) ≤ b) :
    ∃ U ∈ D^(heightN t 230000*n*q),
      2*level P A₁*(1+level P A₁)-b ≤ 𝔼 x ∈ A₁ ×ˢ A₁, forecast P A₁ U x := by
  obtain ⟨i,u,j,v,y⟩ := max_pair μ (middleValue P A₁)
  refine ⟨_,ratio_word big one sym (w _ u) (w _ v),?_⟩
  rw [forecast_exact P h]
  exact (c.lower h e p loss).trans y

end

/-! The projected score on a rounded fibre. -/

section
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

open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}

omit [DecidableEq (Rot E)] in
theorem prediction_flat (A₁ : Finset (Rot E)) (U Z : Rot E) (h : A₂.Nonempty) :
    (𝔼 X ∈ A₂, prediction P A₁ U Z X) ≤ (1+level P A₁)^2*level P A₂ := by
  simp only [prediction,expect_sub_distrib,← mul_expect,expect_add_distrib,expect_const h,dot_mean]
  exact test_complete _ _ _ _ (shifted_norm (lead P A₁) U Z).symm

omit [DecidableEq (Rot E)] in
theorem predict_round (h : A₁.Nonempty) (p : 0 ≤ ε)
    (cl : ‖op (X*R₀*Y⁻¹)-op Z‖ ≤ ε) :
    forecast P A₁ R₀ (X,Y) ≤ prediction P A₁ R₀ Z X + 6*ε := by
  have u : ‖op X*P.starProjection‖ ≤ 1 := by rw [op_left];exact P.starProjection_norm_le
  have w := shifted_error (lead_small P h) R₀ cl u
  have v := shifted_error (lead_small P h) R₀ cl (lead_small P h)
  simp only [forecast,prediction]
  linarith only [(abs_le.mp v).1,mul_le_mul_of_nonneg_left (abs_le.mp w).2
    (show 0 ≤ 2*(1+level P A₁) by linarith only [level_nn P A₁]),
    mul_le_mul_of_nonneg_right (level_le P h) p]

theorem predict_fibre {F : Finset (Rot E × Rot E)}
    (h : A₁.Nonempty) (p : 0 ≤ ε)
    (ne : F.Nonempty) (inj : Set.InjOn Prod.fst (↑F : Set (Rot E × Rot E)))
    (close : ∀ x ∈ F, ‖op (x.1*R₀*x.2⁻¹)-op Z‖ ≤ ε) :
    (𝔼 x ∈ F, forecast P A₁ R₀ x) ≤ (1+level P A₁)^2*level P (F.image Prod.fst)+6*ε := by
  have q := prediction_flat (P:=P) A₁ R₀ Z (ne.image Prod.fst)
  rw [expect_image inj] at q
  refine (expect_le_expect (s := F) (g := fun x => prediction P A₁ R₀ Z x.1+6*ε)
    (fun x e => predict_round h p (close x e))).trans ?_
  rw [expect_add_distrib,expect_const ne]
  exact add_le_add q le_rfl

end

/-! A rounded product is indexed by the net for the normal range. -/

section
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

open scoped BigOperators
variable {g₁ : Rot E × Rot E → Rot E} {b₁ : ℝ}

theorem forecast_bucket (far : HSSeparated A₁ σ) (fine : 2*δ ≤ σ)
    (p : δ ≤ ε)
    (cl : ∀ x ∈ A₁ ×ˢ A₁, ‖op (x.1*R₀*x.2⁻¹) - op (g₁ x*R₀)‖ ≤ δ) (Z : Rot E) :
    (bucket A₁ g₁ Z).image Prod.fst ⊆ A₁ ∧
    ((bucket A₁ g₁ Z).image Prod.fst).card = (bucket A₁ g₁ Z).card ∧
    ((bucket A₁ g₁ Z).Nonempty → (𝔼 x ∈ bucket A₁ g₁ Z, forecast P A₁ R₀ x) ≤
      (1+level P A₁)^2*level P ((bucket A₁ g₁ Z).image Prod.fst) + 6*ε) := by
  have sub : bucket A₁ g₁ Z ⊆ A₁ ×ˢ A₁ := filter_subset _ _
  have z : ∀ x ∈ bucket A₁ g₁ Z, ‖op (x.1*R₀*x.2⁻¹) - op (Z*R₀)‖ ≤ δ := by
    intro x e
    rw [← (mem_filter.mp e).2]
    exact cl x (sub e)
  have inj := round_injective (a:=A₁) (r:=σ) far fine R₀ (Z*R₀) sub
    (fun x hx => (separation_le _ _).trans (z x hx))
  have e : (bucket A₁ g₁ Z).image Prod.fst ⊆ A₁ := by
    intro X h
    obtain ⟨w,f,rfl⟩ := mem_image.mp h
    exact (mem_product.mp (sub f)).1
  refine ⟨e,card_image_of_injOn inj,?_⟩
  intro ne
  obtain ⟨x,w⟩ := ne
  have ep := (norm_nonneg _).trans ((z x w).trans p)
  exact predict_fibre ⟨x.1,(mem_product.mp (sub w)).1⟩ ep ⟨x,w⟩ inj
    (fun i y => (z i y).trans p)

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
