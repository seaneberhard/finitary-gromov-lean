/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTurnQuiet

/-! Numerics for a fixed number of rotations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


variable {t d : ℕ}

theorem turn_small (big : 120000000 ≤ t) (dim : d ≤ t^58260000) :
    4*(d:ℝ) ≤ (t:ℝ)^60000000 := by
  suffices 4*d ≤ t^60000000 by exact_mod_cast this
  have h := Nat.mul_le_mul (show 4 ≤ t by omega) dim
  rw [← pow_succ'] at h
  exact h.trans (Nat.pow_le_pow_right (by omega) (by decide))

theorem turn_fee_fit (big : 120000000 ≤ t) (fee : l ≤ d*t^27187899) :
    60000000*l ≤ d*t^27187900 := by
  have h := Nat.mul_le_mul (show 60000000 ≤ t by omega) fee
  rwa [mul_left_comm t,← pow_succ'] at h

theorem turn_close (big : 120000000 ≤ t) (m : (t:ℝ) ≤ p) :
    2*((↑(60000000:ℕ):ℝ)*(((t:ℝ)^2)⁻¹+2*((p:ℝ)^6)⁻¹)) ≤ 1/20000 := by
  have g : (120000000:ℝ) ≤ t := by exact_mod_cast big
  have tp : 0 < (t:ℝ) := by linarith
  have l : ((p:ℝ)^6)⁻¹ ≤ ((t:ℝ)^2)⁻¹ :=
    inv_anti₀ (by positivity) ((pow_le_pow_left₀ tp.le m 2).trans
      (pow_le_pow_right₀ (by linarith) (by decide)))
  calc
    _ ≤ 2*((t:ℝ)*(((t:ℝ)^2)⁻¹+2*((t:ℝ)^2)⁻¹)) := by
      have h : (↑(60000000:ℕ):ℝ) ≤ t := by norm_num; linarith
      gcongr
    _ = 6/(t:ℝ) := by field_simp; ring
    _ ≤ _ := by rw [div_le_iff₀ tp]; linarith

end Front
end BGT.Gap.Power.Rotations
