/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontDetectResonant

/-! Translating the two bounds back from the twentieth power of the base. -/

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

theorem rebase_inv (t k : ℕ) : invPower (t^20) k = invPower t (20*k) := by
  rw [invPower,invPower,power,power,pow_mul]

theorem detect_pair [FiniteDimensional ℝ F] [Nontrivial E]
    (big : 120000000 ≤ t) (s : ScalarList J K)
    (s' : Finset I) (f : I → Rot E)
    (safe : ReturnFamily J (heightN t 22000000) (t^13200000) (invPower t 24000) s' f)
    (thin : ThinFamily s' f J)
    (v : I → F) (unit : ∀ i ∈ s', ‖v i‖ = 1)
    (dim : finrank ℝ E ≤ t^58260000) (size : finrank ℝ F ≤ finrank ℝ E*t^58260000)
    (large : 2^(finrank ℝ E*t^27180080) < s'.card) :
    ∃ x ∈ s', ∃ y ∈ s', x ≠ y ∧ ¬ Resonance J (t^13200000) ((f x)⁻¹*f y) ∧
      invPower t 15560000 < |⟪v x,v y⟫| := by
  have d : 6000001 ≤ t^20 := le_trans (by omega : 6000001 ≤ t) (Nat.le_self_pow (by decide) _)
  by_contra! h
  apply large.not_ge
  have r : finrank ℝ E ≤ (t^20)^3000001 := by
    rw [← pow_mul]
    exact dim.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have w := detect_scale d s s' f (by rw [← pow_mul,← pow_mul,rebase_inv]; exact safe)
    thin v unit r (by rw [← pow_mul]; exact size)
  rw [← pow_mul,← pow_mul,rebase_inv] at w
  apply w
  intro x u y v ne
  exact or_iff_not_imp_right.mpr (h x u y v ne)

theorem detect_hit [Nontrivial E]
    (big : 120000000 ≤ t) (s : ScalarList J K)
    (s' : Finset I) (f : I → Rot E)
    (safe : ReturnFamily J (heightN t 22000000) (t^13200000) (invPower t 24000) s' f)
    (thin : ThinFamily s' f J) (dim : finrank ℝ E ≤ t^58260000)
    (large : 2^(finrank ℝ E*t^13202560) < s'.card) :
    ∃ x ∈ s', ∃ y ∈ s', x ≠ y ∧ ¬ Resonance J (t^13200000) ((f x)⁻¹*f y) := by
  have d : 6000001 ≤ t^20 := le_trans (by omega : 6000001 ≤ t) (Nat.le_self_pow (by decide) _)
  by_contra! h
  apply large.not_ge
  have r : finrank ℝ E ≤ (t^20)^3000001 := by
    rw [← pow_mul]
    exact dim.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have w := detect_resonant d s s' f (by rw [← pow_mul,← pow_mul,rebase_inv]; exact safe)
    thin r (by rw [← pow_mul]; exact h)
  rw [← pow_mul] at w
  exact w

end Front
end BGT.Gap.Power.Rotations
