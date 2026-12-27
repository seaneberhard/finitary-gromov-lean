/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwirlShield

/-! The price of obtaining a scalar on the selected space. -/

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




theorem twirl_price {d : ℕ} (big : 120000000 ≤ t) (dim : d ≤ t^58260000) :
    2*(2*((d:ℝ)*(tower t 22820000)⁻¹+2*(8*sideErr t))+8*sideErr t) ≤ (tower t 20000)⁻¹ := by
  have q : (d:ℝ) ≤ tower t 40000 := by
    simpa using dim_fee big dim (by decide : 3 < 40000)
      (by norm_num : (1:ℝ) ≤ 80000) (by omega : 1+1 ≤ t)
  have h := inv_fee big (by decide : 40000 < 22820000) q
  have w : (84:ℝ) ≤ tower t 20000 := by
    simpa using dim_fee big dim (by decide : 3 < 20000)
      (by norm_num : (84:ℝ) ≤ 80000) (by omega : 0+1 ≤ t)
  unfold sideErr
  linarith only [h,inv_fee big (by decide : 20000 < 40000) w]

theorem Shield.twirl (v : Shield (relatives s B) t n (reachField η (tower t 22830000)) Q P)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (r : 0 < n) (u : ‖M‖ ≤ 1)
    (g : μ.Compares ((relatives s B)^(heightN t 600000*n*reachField η (tower t 22830000)))
      (sideErr t) (sideErr t) (sideErr t)) :
    ∃ N, LineScalar J K N ∧ ‖N‖ ≤ 1 ∧
       ‖(Front.twirl μ M-N)*P.starProjection‖ ≤ (tower t 20000)⁻¹ := by
  have ep : 0 ≤ 8*sideErr t := mul_nonneg (by norm_num) (inv_pos.mpr (tower_pos _ _)).le
  obtain ⟨N,l,d,e⟩ := v.scalar m z r (twirl_contract μ u) ep (twirl_fix u z.big g)
  exact ⟨N,l,d,e.trans (twirl_price z.big z.dim)⟩

end Front
end BGT.Gap.Power.Rotations
