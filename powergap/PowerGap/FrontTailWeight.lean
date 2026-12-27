/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTailTest

/-! A positive weighted polynomial majorant for rare directional motion. -/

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

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

variable {W H₀ : Rot E → Rot E → ℝ} {R₀ S₀ : Rot E} {Ω₀ : Type}


def weightCost (d : ℝ) (k : ℕ) := (10000:ℝ)^k*(4*d^6*(d*d^(6*k)))
def weightBound (d : ℝ) (k : ℕ) := (10000:ℝ)^k*(4*d)
def charged (W : Rot E → Rot E → ℝ) (M : E →L[ℝ] E) (k : ℕ) (R S : Rot E) :=
  (10000:ℝ)^k*(W R S * gauge M k R S)

theorem charged_test (p : ‖M‖ ≤ 1) (k : ℕ)
    (f : ∀ S, PolyTest 4 (4*dR E^6) (fun R => W R S)) (S : Rot E) :
    PolyTest (4+2*k) (weightCost (dR E) k) (fun R => charged W M k R S) := by
  have c := ((f S).mul (gauge_test p k S)).scale (10000^k)
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 10000^k)] at c
  exact c

theorem charged_pos (p : 0 ≤ W R₀ S₀) (M : E →L[ℝ] E) (k : ℕ) :
    0 ≤ charged W M k R₀ S₀ :=
  mul_nonneg (by positivity) (mul_nonneg p (tail_trace_bounds _ _).1)

theorem charged_pay (p : 0 ≤ W R₀ S₀) (k : ℕ) (v : 1/100 < ‖cross M R₀ S₀‖) :
    W R₀ S₀ ≤ charged W M k R₀ S₀ := by
  unfold charged gauge
  rw [mul_left_comm]
  apply le_mul_of_one_le_right p
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tail_trace_lower (by norm_num) v k)
    (by positivity : (0:ℝ) ≤ 10000^k))
  rw [← mul_pow]
  norm_num

theorem charged_bound (p : ‖M‖ ≤ 1) (m : W R₀ S₀ ≤ 4) (k : ℕ) :
    charged W M k R₀ S₀ ≤ weightBound (dR E) k := by
  have g := (tail_trace_bounds (cross M R₀ S₀) k).2
  have e : 0 ≤ dR E := by unfold dR; positivity
  refine mul_le_mul_of_nonneg_left (mul_le_mul m (g.trans ?_)
    (tail_trace_bounds _ _).1 (by norm_num)) (by positivity)
  exact mul_le_of_le_one_right e (pow_le_one₀ (sq_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (cross_short p _ _)))

end Front
end BGT.Gap.Power.Rotations
