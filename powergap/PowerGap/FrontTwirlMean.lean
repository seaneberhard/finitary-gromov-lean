/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwirlBase

/-! Conjugation by a ratio of two independent rotations with the same distribution. -/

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


def twirl (μ : Law E) (M : E →L[ℝ] E) :=
  μ.mean (carryOp (μ.mean fun V => carryOp M V⁻¹))

omit [FiniteDimensional ℝ E] in
theorem twirl_contract (μ : Law E) (u : ‖M‖ ≤ 1) : ‖twirl μ M‖ ≤ 1 :=
  mean_norm μ (carryOp_bound (mean_norm μ fun _ => carryOp_bound u _))

theorem twirl_fix (u : ‖M‖ ≤ 1)
    (big : 120000000 ≤ t)
    (h : μ.Compares A₁ (sideErr t) (sideErr t) (sideErr t)) :
    Fixed A₁ id (twirl μ M) (8*sideErr t) := by
  have e : 0 ≤ sideErr t := (inv_pos.mpr (tower_pos _ _)).le
  have z : ‖μ.mean (fun V => carryOp M V⁻¹)‖ ≤ 1 :=
    mean_norm μ fun _ => carryOp_bound u _
  exact fun _ hv => (carryOp_fix z h e e _ hv).trans (side_accuracy big)

omit [FiniteDimensional ℝ E] in
theorem twirl_expand (μ : Law E) (M : E →L[ℝ] E) :
    twirl μ M = μ.mean fun U => μ.mean fun V => carryOp M (U*V⁻¹) := by
  simp only [twirl,Law.mean,carryOp,mul_inv_rev,map_mul,mul_assoc,Finset.mul_sum,Finset.sum_mul,
    mul_smul_comm,smul_mul_assoc]

end Front
end BGT.Gap.Power.Rotations
