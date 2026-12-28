/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CrossingUnit

/-! Paying for the fine cells and the displacement corrections. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
open Sketch ShortProbes
set_option exponentiation.threshold 4000000000

namespace DoubleScreen

variable {u t x d a l k i m h w y b c g R : ℕ}
theorem Scale.probes (s : Scale t x) : 22000*t^8002 ≤ t^8003 := by
  rw [show 8003 = (8002:ℕ)+1 by decide,pow_succ' t 8002]
  exact Nat.mul_le_mul_right _ (by have := s.big; omega)

theorem Allowance.cell (u₀ : Allowance t u l c) (s : Scale t x)
    (hp : 2^h ≤ t^27118766) (fit : y*2^h ≤ u) :
    cellCost (t^73407600) x y 22000 (t^8002) h ≤ u*t^39980 := by
  have a := Nat.mul_le_mul fit s.probes
  have b : (x^3*2^h)*t^73407600 ≤ u := by
    have p : x^3 ≤ t^1 := by rw [pow_one]; exact s.small (by decide)
    exact (s.raise (power_mul (power_mul p hp) (le_refl _)) (by decide : 1+27118766+73407600 ≤ 100555600)).trans u₀.low
  have g := s.sum a (b.trans (Nat.le_mul_of_pos_right _ (pow_pos s.pos _)))
  unfold cellCost
  have small : h ≤ t^2 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    have l : t^27118766 ≤ 2^(t^2) := by
      refine (s.up (by decide : 27118766 ≤ 73407600)).trans (s.high.trans ?_)
      exact Nat.pow_le_pow_right (by decide) (s.xt.trans (Nat.le_self_pow (by decide) _))
    exact hp.trans l
  exact s.absorb (fee_mul g small) (by decide)

theorem Allowance.move (u₀ : Allowance t u l c) (s : Scale t x) (ht : h ≤ t) :
    moveCost (t^73407600) x u 22000 (t^8002) h ≤ u*t^32000 := by
  have a : 22000*t^8002*u ≤ u*t^8003 := by rw [mul_comm]; exact Nat.mul_le_mul_left _ s.probes
  have b : x^12*t^73407600 ≤ u*t^8003 := by
    rw [mul_comm]
    exact Nat.mul_le_mul (u₀.dim s) ((s.small (by decide)).trans (Nat.le_self_pow (by decide) _))
  have first := fee_mul (s.sum a b) (show h ≤ t^1 by rwa [pow_one])
  have c₁ : 22000*t^8002*x^2 ≤ t^(8003+1) := power_mul s.probes (by rw [pow_one];exact s.small (by decide))
  have c₂ := s.sum (fee_mul first (s.add
    ((s.small (by decide : 4 ≤ 1490000)).trans (Nat.le_self_pow (by decide) _)) c₁))
    (show x^15*t^73407600 ≤ u*t^(8004+1+(8004+1)) from by
      rw [mul_comm]
      exact Nat.mul_le_mul (u₀.dim s) ((s.small (by decide)).trans (Nat.le_self_pow (by decide) _)))
  exact s.absorb c₂ (by decide)

end DoubleScreen

end Front
end BGT.Gap.Power.Rotations
