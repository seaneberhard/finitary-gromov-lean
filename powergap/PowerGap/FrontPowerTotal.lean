/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPowerStable

/-! Trace sums in the shorter window. -/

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


open Sketch.Spectrum

theorem GoodPower.sum (h : GoodPower J P X t k) (big : 120000000 ≤ t)
    (base : divisorBase ≤ t) (s : ∀ i ≤ orderCap t*orderCap t, ∀ j < i,
      returns J X (k*i) → returns J X (k*j) → returns J X (k*(i-j)))
    (sm : strength P X k ≤ invPower t 5750000) :
    ∑ j ∈ range (t^11500000), strength P X (k*(j+1))^2 ≤ (t:ℝ)^5670 := by
  obtain ⟨b,d,p,m⟩ := power_base big base
  obtain ⟨_,_,_,_,g⟩ := h
  have l : t^11500000 ≤ orderCap t := Nat.pow_le_pow_right (by omega : 0 < t) (by decide)
  have u := stable_powers b d p m l s g
  have v : (↑(t^11500000:ℕ):ℝ)*(strength P X k)^2 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) sm 2)
      (Nat.cast_nonneg _)).trans ?_
    rw [sq,invPower_mul,invPower,power,show 5750000+5750000=11500000 by decide,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (pow_pos (by omega : 0 < t) _).ne')]
  rw [mul_left_comm,Nat.cast_pow t 18,← pow_mul] at u
  exact u.trans ((mul_le_of_le_one_right (by positivity) v).trans
    (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ t) : (1:ℝ) ≤ t) (by decide)))

end Front
end BGT.Gap.Power.Rotations
