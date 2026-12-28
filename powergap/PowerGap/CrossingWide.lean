/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CapConclude
public import PowerGap.CrossingMake

/-! The longer growth window at separation exponent 300. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
open Sketch ShortProbes
set_option exponentiation.threshold 4000000000

namespace DoubleScreen

variable {u t x d a l k i m h w y b c g R : ℕ}
theorem Scale.long_steps (s : Scale t x) :
    ((2^(t^27118764))^2)^1000000000 ≤ period t := by
  unfold period
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [show 27118765 = (27118764:ℕ)+1 by decide,pow_succ t 27118764]
  exact Nat.mul_le_mul_left _ s.many

theorem Scale.window (s : Scale t x) (u₀ : Allowance t u l c) :
    ∃ r' : ℕ, ((2^(t^27118764))^2)^r' ≤ period t ∧
      ((t^73407600)^60)^3 < (t^18/2)^r'*(u*t^39980) := by
  have base : t^17 ≤ t^18/2 := by
    rw [Nat.le_div_iff_mul_le (by decide : (0:ℕ)<2),show 18=17+(1:ℕ) by decide,pow_succ t 17]
    exact Nat.mul_le_mul_left _ s.two
  have z := Nat.pow_le_pow_left base 100000000
  rw [← pow_mul] at z
  refine ⟨1000000000,s.long_steps,?_⟩
  rw [show (1000000000:ℕ)=100000000*10 by decide,pow_mul (t^18/2),← pow_mul (t^73407600),
    show (60:ℕ)*3=18*10 by decide,pow_mul (t^73407600),← pow_mul t 73407600 18]
  have u' := u₀.pos s
  have p := s.pos
  have g := (s.lt (by decide : 73407600*18 < 17*100000000)).trans_le z
  exact (Nat.pow_lt_pow_left g (by decide : (10:ℕ) ≠ 0)).trans_le
    (Nat.le_mul_of_pos_right _ (by positivity))

theorem Scale.duration (s : Scale t x) :
    firstLength x ≤ period t ∧ firstLength x*period t^3*(2*2^(x^8))^6 ≤ period t^4 := by
  have x8 := s.small (by decide : 8 ≤ 1490000)
  have e : (firstLength x)^7 ≤ period t := by
    unfold firstLength period
    rw [show 1+1=(2:ℕ)^1 by decide,← pow_add,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have z : 1+x^8 ≤ t^2 := s.add (i:=1) (by rw [pow_one];exact s.pos) (by rwa [pow_one])
    exact s.raise (power_mul z (by rw [pow_one];have := s.big;omega : 7 ≤ t^1)) (by decide)
  refine ⟨(Nat.le_self_pow (by decide : (7:ℕ) ≠ 0) _).trans e,?_⟩
  change firstLength x * period t ^ 3 * (firstLength x)^6 ≤ period t ^ 4
  rw [mul_right_comm,← pow_succ' (firstLength x) 6,pow_succ' (period t) 3]
  exact Nat.mul_le_mul_right _ e

end DoubleScreen

end Front
end BGT.Gap.Power.Rotations
