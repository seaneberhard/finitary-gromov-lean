/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CapWide

/-! Uniform prices for the five transitions between the six rows. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
open Sketch ShortProbes
set_option exponentiation.threshold 4000000000

namespace Budget

variable {u t x d a l k i m h w y b c g R : ℕ}
theorem Allowance.rank (u₀ : Allowance t u l c) :
    t^63438669*t^27187900 ≤ u*t^39899 := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ u₀.low)
  rw [← pow_add,← pow_add]

theorem Allowance.chain (u₀ : Allowance t u l c) (s : Scale t x) (j : ℕ) :
    linkBits x (t^63438669*t^27187900) (u*t^32000) j ≤ u*t^(39900+j*3) := by
  have pre := u₀.rank
  have v := le_refl (u*t^32000)
  induction j with
  | zero =>
    rw [linkBits]
    exact s.sum pre (s.absorb v (by decide))
  | succ j ih =>
    rw [linkBits]
    have a := fee_mul ih (show x^4 ≤ t^1 by rw [pow_one]; exact s.small (by decide))
    have b := s.sum a (s.absorb v (by omega))
    exact s.absorb (s.sum (s.absorb pre (by omega)) b) (by omega)

theorem Allowance.high_cost (u₀ : Allowance t u l c) (s : Scale t x) :
    u*t^39980*x^4+u*t^32000+18*t^63438669*t^27187900 ≤ l := by
  have a := fee_mul (le_refl (u*t^39980)) (show x^4 ≤ t^1 by rw [pow_one]; exact s.small (by decide))
  have b := s.sum a (Nat.mul_le_mul_left _ (s.up (d:=32000) (by decide)))
  have e : 18*t^63438669*t^27187900 ≤ u*t^(39899+1) := by
    rw [mul_assoc,mul_comm]
    exact fee_mul u₀.rank (by rw [pow_one];have := s.big;omega)
  exact (s.absorb (s.sum b (s.absorb e (by decide))) (by decide)).trans u₀.high

theorem Scale.rich (s : Scale t x) (u : ℕ) :
    4*cardRate x^1500000*(u*t^32000) ≤ u*t^39980 := by
  rw [mul_comm]
  exact s.absorb (fee_mul (le_refl _) s.toBase.quota.2) (by decide)

theorem Scale.group_price (s : Scale t x) :
    t^54000000 * (2*(t^18)^1506601) * t^9503674 ≤ t^63438669*t^27187900 := by
  rw [← pow_mul]
  have b := power_mul (show 2 ≤ t^1 by rw [pow_one];exact s.two)
    (le_refl (t^(18*1506601)))
  rw [← pow_add t 63438669]
  exact s.raise (power_mul (power_mul (le_refl _) b) (le_refl _)) (by decide)

theorem Allowance.sum_cost (u₀ : Allowance t u l c) (s : Scale t x) :
    (t^54000000*(2*(t^18)^1506601)*t^9503674+
     (linkBits x (t^63438669*t^27187900) (u*t^32000) 5*x^4+u*t^32000))*
     cardRate x^1500000 < u*t^39980 := by
  have a := fee_mul (u₀.chain s 5) (show x^4 ≤ t^1 by rw [pow_one];exact s.small (by decide))
  have b := s.sum a (Nat.mul_le_mul_left _ (s.up (d:=32000) (by decide)))
  have d := s.sum (s.absorb (s.group_price.trans u₀.rank) (by decide : 39899 ≤ 39900+5*3+1+1)) b
  exact (fee_mul d s.toBase.quota.1).trans_lt
    (Nat.mul_lt_mul_of_pos_left (s.lt (by decide)) (u₀.pos s))

end Budget

end Front
end BGT.Gap.Power.Rotations
