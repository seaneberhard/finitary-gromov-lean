/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.RampFinish

/-! The improved bound pays for all free summands at the next dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch ShortProbes
set_option exponentiation.threshold 400000000

namespace Relay

variable {Q t x y : ℕ}

theorem profile :
    Profile 66459580 27188000 1506598 4506600 18 53934995 14653415 := by
  constructor <;> decide

theorem Scale.grid_price (s : Scale t x) (prior : Prior Q 1285715 4285740)
    (floor : Q ≤ t) :
    ∀ u ≥ t^21, CoveredProducts (2^(t^27118764)) (t^63000000)
      (2^(t^63000000*u^1285741)) (fineBits (t^63000000) (t^21) 1285741 u) := by
  have big := s.big
  have lo := Nat.le_self_pow (by decide : (21:ℕ) ≠ 0) t
  have eq : (t^21)^3000000=t^63000000 := by rw [← pow_mul]
  refine fineBits_cover (D:=3000000) (G:=1285740) (by omega)
    (by omega) (by decide) (by rw [eq]; omega) ?_ eq.ge
  intro y hy E _ _ _ _ W C d num packed cover
  have u := prior (t^21) (floor.trans lo) y hy W C
  rw [← pow_mul t 21 1285715] at u
  apply u d num packed
  have len : 2^(t^(21*1285715)) ≤ (2:ℕ)^(t^27118764) :=
    Nat.pow_le_pow_right (by decide) (s.up (by decide))
  intro X hx
  obtain ⟨Y,hy,z⟩ := cover _ (pow_subset_pow_right (mem_insert_self _ _) len hx)
  exact ⟨Y,hy,z.trans (precision_shrink (by positivity) len)⟩

theorem Scale.total (s : Scale t x) :
    (t^63000000*(2*(t^21)^1285741)*t^3539585+x^16*t^66459580)*
      cardRate x^1715000 < t^93647560 := by
  have a := s.group_price
  rw [← pow_add t 66459580] at a
  have b : x^16*t^66459580 ≤ t^(66459580+27187900) := by
    rw [mul_comm,pow_add]
    exact Nat.mul_le_mul_left _ ((s.small (by decide)).trans (Nat.le_self_pow (by decide) _))
  exact (power_mul (s.add a b) s.toBase.relay_quota.1).trans_lt (s.lt (by decide))

theorem Scale.rich_grid (s : Scale t x) :
    4*cardRate x^1715000*(x^16*t^66459580) ≤ t^93647560 := by
  have h : x^16 ≤ t^1 := by rw [pow_one]; exact s.small (by decide)
  exact s.raise (power_mul s.toBase.relay_quota.2 (power_mul h (le_refl _))) (by decide)

end Relay

end Front
end BGT.Gap.Power.Rotations
