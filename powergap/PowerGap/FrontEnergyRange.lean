/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontEnergyGain

/-! Rounding a pair at the expanded net using the ordinary word bound. -/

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

open scoped BigOperators
variable {g₁ : Rot E × Rot E → Rot E} {b₁ : ℝ}


omit [FiniteDimensional ℝ E]

theorem within_window (big : 120000000 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (u : R₀ ∈ D^(heightN t 800000*n*q))
    (x : X ∈ normalRange D T q (heightN t 300000*n))
    (y : Y ∈ normalRange D T q (heightN t 300000*n)) :
    X*R₀*Y⁻¹*R₀⁻¹ ∈ normalRange D T q (expandAt t*n) := by
  have v := range_mul one x (range_act one sym (range_inv sym y) u)
  rw [mul_assoc X R₀, mul_assoc X]
  have b := Nat.mul_le_mul_right n (height_le big (by decide : 300000 ≤ 800000))
  have c := Nat.mul_le_mul_right n (height_factor big (le_refl (heightN t 800000))
    (by decide) (by decide : 800000 < 1000000) (by decide : 4 ≤ 80000))
  rw [mul_assoc] at c
  exact range_le one (by unfold expandAt;omega) v

theorem round_window (big : 120000000 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (net : BestNet (normalRange D T q (expandAt t*n)) A₂ (2*gridTheta t))
    (w : A₁ ⊆ normalRange D T q (heightN t 300000*n))
    (u : R₀ ∈ D^(heightN t 800000*n*q)) :
    ∃ f : Rot E × Rot E → Rot E, (∀ x ∈ A₁ ×ˢ A₁, f x ∈ A₂) ∧
      ∀ x ∈ A₁ ×ˢ A₁, ‖op (x.1*R₀*x.2⁻¹)-op (f x*R₀)‖ ≤ 2*gridTheta t := by
  have h (x : Rot E × Rot E) (v : x ∈ A₁ ×ˢ A₁) :=
    net.cover _ (within_window big one sym u (w (mem_product.mp v).1) (w (mem_product.mp v).2))
  choose! f m d using h
  refine ⟨f,m,fun x hx => ?_⟩
  have b := d x hx
  rw [← ud.right R₀,mul_assoc _ R₀⁻¹,inv_mul_cancel,mul_one] at b
  exact b

end Front
end BGT.Gap.Power.Rotations
