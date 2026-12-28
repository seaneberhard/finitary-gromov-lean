/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CrossingTools

/-! Rounding the logarithm of the product length to a power of two. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
open Sketch ShortProbes
set_option exponentiation.threshold 4000000000

namespace DoubleScreen

variable {u t x d a l k i m h w y b c g R : ℕ}
theorem Scale.round (s : Scale t x) {i : ℕ} :
    ∃ h : ℕ, t^i ≤ 2^h ∧ 2^h ≤ t^(i+1) := by
  have p := Nat.pow_log_le_self 2 (pow_pos s.pos i).ne'
  refine ⟨Nat.log 2 (t^i)+1,(Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le,?_⟩
  rw [pow_succ,pow_succ]
  exact Nat.mul_le_mul p s.two

theorem Scale.log_gain (s : Scale t x) :
    32*(t^73407600)^3 ≤ 2^(x^2) := by
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left s.high 3)).trans ?_
  rw [← pow_mul,show (32:ℕ)=2^5 by decide,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have z : 5 ≤ x := by have := s.large; omega
  rw [sq]
  nlinarith only [z]

theorem Scale.branch (s : Scale t x) :
    1+t^8000*x^2 ≤ t^8002 := by
  have z : t^8000*x^2 ≤ t^8001 := by
    rw [show 8001=8000+(1:ℕ) by decide,pow_succ]
    exact Nat.mul_le_mul_left _ (s.small (by decide))
  exact s.add (Nat.one_le_pow _ _ s.pos) z

theorem Scale.capacity (s : Scale t x) :
    (t^8002)^22000 ≤ (t^73407600)^6 := by
  rw [← pow_mul,← pow_mul]
  exact s.up (by decide)

theorem Scale.reserve (s : Scale t x) (p : y ≤ t^28000000) :
    (y+3)*(t^73407600)^2 < (t^8000)^22000 := by
  have le : 3 ≤ t^28000000 := (by have := s.big; omega : 3 ≤ t).trans
    (Nat.le_self_pow (by decide) _)
  rw [← pow_mul,← pow_mul]
  exact (power_mul (s.add p le) (le_refl _)).trans_lt (s.lt (by decide))

end DoubleScreen

end Front
end BGT.Gap.Power.Rotations
