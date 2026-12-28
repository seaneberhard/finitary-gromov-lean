/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CrossingCosts

/-! Word lengths for the separate uses of the ambient cover. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
open Sketch ShortProbes
set_option exponentiation.threshold 4000000000

namespace DoubleScreen

variable {u t x d a l k i m h w y b c g R : ℕ}
def period (t : ℕ) := 2^(t^27118765)
def long (t : ℕ) := 2^(t^27187999)

theorem Scale.p2 (s : Scale t x) : 2 ≤ period t :=
  Nat.le_self_pow (pow_pos s.pos _).ne' _

theorem Scale.p4 (s : Scale t x) : 4 ≤ period t :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ t^27118765 from
    s.two.trans (Nat.le_self_pow (by decide) _))

theorem Scale.p_big (s : Scale t x) : (t^73407600)^300 ≤ period t := by
  refine (Nat.pow_le_pow_left s.high 300).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have rt : 300 ≤ t := by have := s.big; omega
  have p := Nat.mul_le_mul s.xt rt
  rw [← sq] at p
  exact s.raise p (by decide)

theorem Scale.p₀ (s : Scale t x) : 2^(x^16*t^60000) ≤ period t := by
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul_right _ (s.small (by decide : 16 ≤ 1490000))).trans ?_
  rw [← pow_succ']
  exact s.up (by decide)

theorem Scale.p_long (s : Scale t x) : (period t)^8 ≤ long t := by
  unfold long period
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul_left _ (by have := s.big; omega : 8 ≤ t)).trans ?_
  rw [← pow_succ]
  exact s.up (by decide)

theorem Scale.net (s : Scale t x) (hp : 2^h ≤ t^27118766) :
    2^(x^16*(2^h*t^60000)) ≤ long t := by
  apply Nat.pow_le_pow_right (by decide)
  have w := power_mul hp (le_refl (t^60000))
  exact s.raise (power_mul (show x^16 ≤ t^1 by rw [pow_one];exact s.small (by decide)) w) (by decide)

theorem Scale.len (s : Scale t x) (hp : 2^h ≤ t^27118766) :
    ((period t)^4*2+(period t)^4*2)*2^(x^16*(2^h*t^60000)) ≤ long t := by
  have e : (period t)^4*2+(period t)^4*2 ≤ (period t)^5 := by
    rw [← mul_two, mul_assoc,pow_succ (period t) 4]
    exact Nat.mul_le_mul_left _ s.p4
  refine (Nat.mul_le_mul_right _ e).trans ?_
  unfold period long
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have a := power_mul hp (le_refl (t^60000))
  have z := power_mul (show x^16 ≤ t^1 by rw [pow_one];exact s.small (by decide)) a
  have y : t^27118765*5 ≤ t^(1+(27118766+60000)) := by
    have w := Nat.mul_le_mul_left (t^27118765) (by have := s.big; omega : 5 ≤ t)
    rw [← pow_succ] at w
    exact s.raise w (by decide)
  exact s.raise (s.add y z) (by decide)

end DoubleScreen

end Front
end BGT.Gap.Power.Rotations
