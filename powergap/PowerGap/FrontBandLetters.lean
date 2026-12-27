/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBandAction

/-! Simultaneous correction with a uniform exponential accuracy. -/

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

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}


open scoped Classical

def cellRadius (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  (10^11*dR E^5)⁻¹

omit [FiniteDimensional ℝ E] in
theorem cell_small (p : 1 ≤ dR E) (h : δ ≤ cellRadius E) :
    4*dR E^5*δ ≤ 1 ∧ δ ≤ 1/10^10 := by
  have g : 1 ≤ dR E^5 := one_le_pow₀ p
  have a : (10:ℝ)^11*dR E^5 * δ ≤ 1 := by
    rw [mul_comm,← le_div_iff₀ (by positivity),one_div];exact h
  have z : (10:ℝ)^10 ≤ 10^11*dR E^5 := by linarith only [g]
  refine ⟨by linarith only [a],h.trans (by rw [one_div];exact inv_anti₀ (by norm_num) z)⟩

theorem small_band_action (p : 0 < dR E) (v : commError (op X) Y ≤ δ)
    (h : 8*dR E^5*δ ≤ a) (sm : a < 1) :
    ∃ g : BandGroup (angleBasis X) (angleBand X),
      Tracks (angleBasis X) (angleBand X) Y g (2*a) := by
  have l (z : Set ℝ) := band_correct ((band_comm p v z).trans h) sm
  choose g hg using l
  exact ⟨g,hg⟩

omit [FiniteDimensional ℝ E] in
theorem conjugate_distance (X Y Z : Rot E) :
    commError (op X) (Z⁻¹*Y) = ‖op (Z*X*Z⁻¹) - op (Y*X*Y⁻¹)‖ := by
  rw [commError_as_conjugate,← map_mul,← map_mul,← op_left Z,← op_right Z⁻¹ (op Z * _),
    mul_sub,sub_mul]
  simp only [← map_mul,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left,
    mul_inv_cancel,mul_one]

end Front
end BGT.Gap.Power.Rotations
