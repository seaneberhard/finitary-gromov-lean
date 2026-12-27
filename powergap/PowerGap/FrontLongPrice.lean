/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLongRows

/-! Reserve the mean error as a small fraction of the squared trace. -/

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


theorem row_price (a : Adjusted t (finrank ℝ E) u) {h : ℕ}
    {R : Fin 4 → E →L[ℝ] E}
    (g : μ.mean (scaledErrors u h 300000 R M N) ≤ 1/2) :
    μ.mean (scaledErrors u h 2 R M N) ≤ (power t 12500000)⁻¹ := by
  have f := a.big
  have q : power t 12500000 ≤ (power u 299998)^2 := by
    rw [sq,power_mul]
    exact Nat.cast_le.mpr (a.down (by decide))
  have v : 0 < power t 12500000 := power_pos (by omega) _
  rw [← one_div]
  refine le_trans ?_ (one_div_le_one_div_of_le v q)
  apply (le_div_iff₀' (v.trans_le q)).mpr
  unfold scaledErrors at g ⊢
  rw [weighted_mean] at g ⊢
  rw [← mul_assoc,← mul_assoc,← mul_pow,power_mul]
  exact g.trans (by norm_num)

end Front
end BGT.Gap.Power.Rotations
