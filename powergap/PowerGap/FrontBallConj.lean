/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPairMargin

/-! Allowing conjugation by the averaging law while keeping the small-ball test. -/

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

variable {U₁ U₂ : Rot E} {L₁ L₂ : ℕ} {σ₁ σ₂ : ℝ}


theorem BallWord.inv (h : BallWord D L₁ n δ b X) (sym : D⁻¹ = D) :
    BallWord D L₁ n δ b X⁻¹ :=
  ⟨word_inv sym h.mem,h.bound.inv⟩

omit [FiniteDimensional ℝ E] in
theorem BallWord.conj (h : BallWord D L₁ n δ b X) (o : 1 ∈ D) (sym : D⁻¹ = D)
    (g : Y ∈ D^q) (le : L₂ + 2*q ≤ L₁) :
    BallWord D L₂ (n+2*q) δ b (Y⁻¹*X*Y) := by
  have m := inner_word sym (word_inv sym g) h.mem
  rw [inv_inv] at m
  exact ⟨m,h.bound.conj o sym g le⟩

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem shifted_size (Y X : Rot E) :
    ‖offset (Y⁻¹*X*Y)‖ = ‖offset X‖ := by
  simpa only [inv_inv] using inner_offset Y⁻¹ X

theorem BallWord.near_conjugates (h : BallWord D L₁ n (invPower t 3000000001) b X)
    (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^58260000)
    (o : 1 ∈ D) (sym : D⁻¹ = D) (bp : 0 ≤ b)
    (x : ‖offset X‖ ≤ 1/4) (len : t^16*(n+2*q)+2*q ≤ L₁)
    (c : b ≤ tower t 22722000*(tower t 22724000)⁻¹) (u : Y ∈ D^q) (v : Z ∈ D^q) :
    commError (op (Y⁻¹*X*Y)) (Z⁻¹*X*Z) ≤ (tower t 22722000)⁻¹ :=
  near_pair big dim o sym bp (h.conj o sym u len) (h.conj o sym v len)
    ((shifted_size _ _).le.trans x) ((shifted_size _ _).le.trans x) le_rfl c

end Front
end BGT.Gap.Power.Rotations
