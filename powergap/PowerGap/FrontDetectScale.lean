/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontDetectDecay

/-! Using a larger base to cover the full dimension and cutoff. -/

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


open Sketch.Spectrum

omit [DecidableEq (Rot E)] in
theorem detect_scale [FiniteDimensional ℝ F] [Nontrivial E]
    (big : 6000001 ≤ t) (s : ScalarList J K)
    (s' : Finset I) (f : I → Rot E)
    (safe : ReturnFamily J (2^(t^1100000)) (t^660000) (invPower t 1200) s' f)
    (thin : ThinFamily s' f J)
    (v : I → F) (unit : ∀ i ∈ s', ‖v i‖ = 1)
    (dim : finrank ℝ E ≤ t^3000001) (size : finrank ℝ F ≤ finrank ℝ E*t^2913000)
    (pair : ∀ x ∈ s', ∀ y ∈ s', x ≠ y → |⟪v x,v y⟫| ≤ invPower t 778000 ∨
      Resonance J (t^660000) ((f x)⁻¹*f y)) :
    s'.card ≤ 2^(finrank ℝ E*t^1359004) := by
  have dp : 0 < finrank ℝ E := finrank_pos
  have q : t^660000 ≤ t^757761 := Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨w⟩ := build_screen (labels_card E) big dp dim (pow_pos (by omega) _) q
    (by decide : 3 ≤ 400000) (by decide) (by decide : 4 ≤ 1200) (by decide : 3 < 1050000)
    (by decide : 1050000 < 1100000)
  have d := degree_price big (le_refl (t^660000)) (finrank ℝ E) 400000
  exact detect_card (i:=777998) (j:=1359000) big w s s' f safe thin v unit dim size
    (by decide : 2+(400000+660000+19) ≤ 1359000) (by decide) (by decide) (by decide) d
    (detect_decay big (by decide) (by decide) _) pair

end Front
end BGT.Gap.Power.Rotations
