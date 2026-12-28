/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CrossingLength

/-! Length and precision for the relative words in the product model. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
open Sketch ShortProbes
set_option exponentiation.threshold 4000000000

namespace DoubleScreen

variable {u t x d a l k i m h w y b c g R : ℕ}
theorem Scale.env (s : Scale t x) :
    envelope (period t) x (t^60000) ≤ (period t)^6 := by
  have a : (period t)^4+(period t)^4 ≤ (period t)^5 := by
    rw [← mul_two,pow_succ (period t) 4]
    exact Nat.mul_le_mul_left _ s.p2
  exact (Nat.mul_le_mul a s.p₀).trans_eq (pow_succ _ _).symm

theorem Scale.len₀ (s : Scale t x) :
    envelope (period t) x (t^60000)*2 ≤ long t := by
  have h := Nat.mul_le_mul s.env s.p2
  rw [← pow_succ] at h
  exact h.trans ((Nat.pow_le_pow_right (by have := s.p2;omega : 0 < period t)
    (by decide : 6+1 ≤ 8)).trans s.p_long)

theorem Scale.cap (s : Scale t x) (hp : 2^h ≤ t^27118766) :
    2^h*t^60000 ≤ t^73407600 ∧ (x^3*2^h+3)*(t^73407600)^2 < (t^8000)^22000 := by
  have p := power_mul hp (le_refl (t^60000))
  have w := power_mul (show x^3 ≤ t^1 by rw [pow_one];exact s.small (by decide)) hp
  exact ⟨s.raise p (by decide),s.reserve (s.raise w (by decide))⟩

end DoubleScreen

end Front
end BGT.Gap.Power.Rotations
