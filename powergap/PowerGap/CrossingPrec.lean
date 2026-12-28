/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CrossingReal

/-! Calibrating the radii before and after lifting the letters. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
open Sketch ShortProbes
set_option exponentiation.threshold 4000000000

namespace DoubleScreen

variable {u t x d a l k i m h w y b c g R : ℕ}
theorem Scale.real_p (s : Scale t x) : (4:ℝ) ≤ period t := by exact_mod_cast s.p4

theorem Scale.short (s : Scale t x) :
    (((period t)^4:ℕ):ℝ)*(2*(2*((period t:ℝ)^24)⁻¹)) ≤ invPower (t^73407600) 300 := by
  have b := s.real_p
  have w : (1:ℝ) ≤ period t := by linarith
  have d : (((period t)^4:ℕ):ℝ) ≤ (period t:ℝ)^6 := by
    rw [Nat.cast_pow]; exact pow_le_pow_right₀ w (by decide)
  refine (track_margin b d).trans ?_
  have g := s.p_big.trans (Nat.le_self_pow (by decide : (8:ℕ) ≠ 0) _)
  have tp := s.pos
  unfold invPower power
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact_mod_cast g

theorem Scale.radius (s : Scale t x) (hp : t^27118765 ≤ 2^h) :
    2*invPower (t^73407600) (100*2^h)+2*((((period t)^4:ℕ):ℝ)*
      (2*(2*((period t:ℝ)^24)⁻¹))) ≤ ((period t:ℝ)^4)⁻¹ := by
  have b := s.real_p
  have w : (1:ℝ) ≤ period t := by linarith
  have d : (((period t)^4:ℕ):ℝ) ≤ (period t:ℝ)^6 := by
    rw [Nat.cast_pow]; exact pow_le_pow_right₀ w (by decide)
  have g : (period t)^8 ≤ (t^73407600)^(100*2^h) := by
    unfold period
    rw [← pow_mul,mul_comm 100]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul hp (by decide : 8 ≤ 100))).trans
      (Nat.pow_le_pow_left (s.two.trans (Nat.le_self_pow (by decide) _)) _)
  have tp := s.pos
  unfold invPower power
  exact cells_margin b d (by positivity) (by exact_mod_cast g)

end DoubleScreen

end Front
end BGT.Gap.Power.Rotations
