/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontEnergyTest

/-! Symmetric ratio sampling and a maximizing sample in the support. -/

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

end Front
end BGT.Gap.Power.Rotations
