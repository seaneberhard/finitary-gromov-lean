/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontEnergyBase

/-! An almost invariant projection retains the seed trace on all short conjugates. -/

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


theorem projected_turn (k : commError P.starProjection Y ≤ a) (X : Rot E) :
    |tau (P.starProjection*op (Y*X*Y⁻¹))-tau (P.starProjection*op X)| ≤ a := by
  have e : tau (P.starProjection*op (Y*X*Y⁻¹)) - tau (P.starProjection*op X) =
      tau ((P.starProjection*op Y-op Y*P.starProjection)*op X*op Y⁻¹) := by
    rw [sub_mul,sub_mul,map_sub,map_mul op,map_mul op,← mul_assoc,← mul_assoc,
      mul_assoc (op Y) P.starProjection,mul_assoc (op Y),tau_comm (op Y),mul_assoc _ (op Y⁻¹) (op Y),
      ← map_mul op Y⁻¹ Y,inv_mul_cancel,map_one,mul_one]
  rw [e]
  refine (tau_bound _).trans ?_
  rw [op_right,op_right]
  exact k

theorem projected_mean [Nontrivial E] (h : A₁.Nonempty)
    (c : ∀ Y ∈ A₁, |tau (P.starProjection*op Y)-b| ≤ ε) :
    |b| ≤ ‖frame (lead P A₁)‖+ε := by
  have l := expect_le (s:=A₁) h (fun U u => (abs_le.mp (c U u)).2)
  have r := le_expect (s:=A₁) h (fun U u => (abs_le.mp (c U u)).1)
  have d : (𝔼 U ∈ A₁, tau (P.starProjection*op U)) = tau (lead P A₁) := by
    simpa only [mul_one,lead,tau_comm (rotMean A₁)] using mean_linear A₁ P.starProjection 1
  rw [expect_sub_distrib,expect_const h,d] at l r
  have j := inner_estimate (frame (lead P A₁)) (frame_unit (1 : Rot E)).le
  rw [real_inner_comm,frame_inner,adj_op_inv,inv_one,map_one,one_mul] at j
  exact abs_le.mpr ⟨by linarith only [l,(abs_le.mp j).1],by linarith only [r,(abs_le.mp j).2]⟩

end Front
end BGT.Gap.Power.Rotations
