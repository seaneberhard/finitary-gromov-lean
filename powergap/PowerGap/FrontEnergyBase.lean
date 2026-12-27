/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontEnergyReserve

/-! The smaller net supplies a lower bound for both cardinalities. -/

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


omit [FiniteDimensional ℝ E] in
theorem RangePair.cards (g : RangePair D T q t n A₁ A₂) (one : 1 ∈ D) :
    0 < A₁.card ∧ 2^Nat.log 2 A₁.card ≤ A₁.card ∧ A₁.card ≤ A₂.card := by
  have h := g.small.positive ⟨1,range_one one _ _ _⟩
  have w : n ≤ expandAt t*n := Nat.le_mul_of_pos_left n (height_pos _ _)
  exact ⟨h,Nat.pow_log_le_self 2 h.ne',g.large.bound _ (g.small.sub.trans
    (range_le one w)) g.small.sep⟩

omit [FiniteDimensional ℝ E] in
theorem unpack_size {z : ℕ} (p : 2*(2^j*(k+t^4)+2) ≤ H)
    (c : 2^H ≤ 2^charges t k j*z) : 2^(H/2) ≤ z := by
  have a := charge_bound (k:=k) (t:=t) (le_refl j)
  have b := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show charges t k j+H/2 ≤ H by omega)).trans c
  rw [pow_add] at b
  exact Nat.le_of_mul_le_mul_left b (by positivity)

end Front
end BGT.Gap.Power.Rotations
