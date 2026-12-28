/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CrossingWide

/-! Uniform prices for six transitions through seven levels. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
open Sketch ShortProbes
set_option exponentiation.threshold 4000000000

variable {t x : ℕ}

theorem Base.crossing_quota (b : Base t x) :
    cardRate x^2410000 ≤ t^5 ∧ 4*cardRate x^2410000 ≤ t^18 := by
  have h := b.big
  have a : cardRate x^2410000 ≤ t^5 := by
    unfold cardRate
    rw [← pow_mul]
    exact b.left_at (by decide)
  refine ⟨a,?_⟩
  rw [mul_comm]
  exact (Nat.mul_le_mul a (by omega : 4 ≤ t)).trans
    ((pow_succ _ _).symm.le.trans (Nat.pow_le_pow_right b.pos (by decide)))

theorem Base.crossing_overhead (b : Base t x) :
    wordRate x^2410000 ≤ (2:ℕ)^(t^6) := by
  have head := b.big
  have e := b.left_at (by decide : 8 ≤ (14900000:ℕ))
  have f : 1 ≤ t^5 := Nat.one_le_iff_ne_zero.mpr (by have := b.pos; positivity)
  unfold wordRate
  rw [← pow_succ',← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ (t^5*2)*2410000 := Nat.mul_le_mul_right _ (by omega)
    _ ≤ t^5*t := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
    _ = _ := (pow_succ _ _).symm

namespace DoubleScreen

variable {u t x d a l k i m h w y b c g R : ℕ}
theorem Allowance.rank (u₀ : Allowance t u l c) :
    t^73407600*t^27187900 ≤ u*t^39900 := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ u₀.low)
  rw [← pow_add,← pow_add]

theorem Allowance.chain (u₀ : Allowance t u l c) (s : Scale t x) (j : ℕ) :
    linkBits x (t^73407600*t^27187900) (u*t^32000) j ≤ u*t^(39910+j*3) := by
  have pre := u₀.rank
  have v := le_refl (u*t^32000)
  induction j with
  | zero =>
    rw [linkBits]
    exact s.sum (s.absorb pre (by decide : 39900 ≤ 39909)) (s.absorb v (by decide))
  | succ j ih =>
    rw [linkBits]
    have a := fee_mul ih (show x^4 ≤ t^1 by rw [pow_one]; exact s.small (by decide))
    have b := s.sum a (s.absorb v (by omega))
    exact s.absorb (s.sum (s.absorb pre (by omega)) b) (by omega)

theorem Allowance.high_cost (u₀ : Allowance t u l c) (s : Scale t x) :
    u*t^39980*x^4+u*t^32000+21*t^73407600*t^27187900 ≤ l := by
  have a := fee_mul (le_refl (u*t^39980)) (show x^4 ≤ t^1 by rw [pow_one]; exact s.small (by decide))
  have b := s.sum a (Nat.mul_le_mul_left _ (s.up (d:=32000) (by decide)))
  have e : 21*t^73407600*t^27187900 ≤ u*t^(39900+1) := by
    rw [mul_assoc,mul_comm]
    exact fee_mul u₀.rank (by rw [pow_one];have := s.big;omega)
  exact (s.absorb (s.sum b (s.absorb e (by decide))) (by decide)).trans u₀.high

theorem Scale.rich (s : Scale t x) (u : ℕ) :
    4*cardRate x^2410000*(u*t^32000) ≤ u*t^39980 := by
  rw [mul_comm]
  exact s.absorb (fee_mul (le_refl _) s.toBase.crossing_quota.2) (by decide)

theorem Scale.group_price (s : Scale t x) :
    t^70480008 * (2*(t^18)^1506025) * t^3003606 ≤ t^73407600*t^27187900 := by
  rw [← pow_mul]
  have b := power_mul (show 2 ≤ t^1 by rw [pow_one];exact s.two)
    (le_refl (t^(18*1506025)))
  rw [← pow_add t 73407600]
  exact s.raise (power_mul (power_mul (le_refl _) b) (le_refl _)) (by decide)

theorem Allowance.sum_cost (u₀ : Allowance t u l c) (s : Scale t x) :
    (t^70480008*(2*(t^18)^1506025)*t^3003606+
     (linkBits x (t^73407600*t^27187900) (u*t^32000) 6*x^4+u*t^32000))*
     cardRate x^2410000 < u*t^39980 := by
  have a := fee_mul (u₀.chain s 6) (show x^4 ≤ t^1 by rw [pow_one];exact s.small (by decide))
  have b := s.sum a (Nat.mul_le_mul_left _ (s.up (d:=32000) (by decide)))
  have d := s.sum (s.absorb (s.group_price.trans u₀.rank) (by decide : 39900 ≤ 39910+6*3+1+1)) b
  exact (fee_mul d s.toBase.crossing_quota.1).trans_lt
    (Nat.mul_lt_mul_of_pos_left (s.lt (by decide)) (u₀.pos s))

end DoubleScreen

end Front
end BGT.Gap.Power.Rotations
