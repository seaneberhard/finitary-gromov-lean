/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontMiddleLower

/-! The middle rotation can be taken from a controlled range of ordinary words. -/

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

omit [FiniteDimensional ℝ E] in
theorem ratio_word (big : 120000000 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (x : X ∈ D^(heightN t 700000*n*q)) (y : Y ∈ D^(heightN t 700000*n*q)) :
    X*Y⁻¹ ∈ D^(heightN t 800000*n*q) := by
  have h := height_factor big (le_refl (heightN t 700000)) (by decide)
    (by decide : 700000 < 800000) (by decide : 2 ≤ 80000)
  refine pow_subset_pow_right one
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)) ?_
  rw [two_mul,add_mul,add_mul,pow_add]
  exact mul_mem_mul x (word_inv sym y)

theorem middle_choice (big : 120000000 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (w : LawWords μ D (heightN t 700000*n*q))
    (c : TraceFactors μ P δ ε) (h : A₁.Nonempty)
    (e : 0 ≤ ε) (p : 0 ≤ δ) (loss : 16*(δ*level P A₁+ε) ≤ b) :
    ∃ U ∈ D^(heightN t 800000*n*q),
      2*level P A₁*(1+level P A₁)-b ≤ 𝔼 x ∈ A₁ ×ˢ A₁, forecast P A₁ U x := by
  obtain ⟨i,u,j,v,y⟩ := max_pair μ (middleValue P A₁)
  refine ⟨_,ratio_word big one sym (w _ u) (w _ v),?_⟩
  rw [forecast_exact P h]
  exact (c.lower h e p loss).trans y

end Front
end BGT.Gap.Power.Rotations
