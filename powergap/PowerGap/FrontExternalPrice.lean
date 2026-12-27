/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontExternalSmall

/-! Absorbing the normalized scalar residual in the energy estimate. -/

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


omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]

theorem external_absorb (big : 120000000 ≤ t) (p : 0 ≤ a)
    (u : b^2 ≤ 4*a^2+(tower t 22706000)⁻¹)
    (v : a ≤ 9*(tower t 22710000)⁻¹+b/25) : b ≤ (tower t 22700000)⁻¹ := by
  have l := inv_gap big (by decide : 22700000 < 22706000)
    ((by norm_num : (4:ℝ) ≤ 80000).trans (tower_big (by omega : 6000001 ≤ t) _ (by decide)))
    (by omega : 2+1 ≤ t)
  have r := inv_const big (by decide : 22700000 < 22710000)
    (by decide) (by norm_num : (100:ℝ) ≤ 80000)
  by_contra! y
  have t₁ : a ≤ b/4 := by
    linarith only [y,r,v,inv_pos.mpr (tower_pos t 22700000)]
  have k := pow_le_pow_left₀ p t₁ 2
  have w := pow_lt_pow_left₀ y (inv_pos.mpr (tower_pos t 22700000)).le (by decide : 2 ≠ 0)
  linarith only [w,l,k,u,sq_nonneg b]

theorem external_price {d : ℕ} (big : 120000000 ≤ t) (dim : d ≤ t^58260000) :
    2*(2*((d:ℝ)*(tower t 22820000)⁻¹+2*(tower t 22700000)⁻¹)+
      (tower t 22700000)⁻¹) ≤ (tower t 22600000)⁻¹ := by
  have q : (d:ℝ) ≤ tower t 22700000 := by
    simpa using dim_fee big dim (by decide : 3 < 22700000)
      (by norm_num : (1:ℝ) ≤ 80000) (by omega : 1+1 ≤ t)
  have h := inv_fee big (by decide : 22700000 < 22820000) q
  linarith only [h,inv_const big (by decide : 22600000 < 22700000)
    (by decide) (by norm_num : (14:ℝ) ≤ 80000)]

end Front
end BGT.Gap.Power.Rotations
