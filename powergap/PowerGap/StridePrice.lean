/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.StrideFinish

/-! The improved bound pays for all free summands at the next dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch ShortProbes
set_option exponentiation.threshold 400000000

namespace Runway

variable {Q t x y : ℕ}

theorem profile :
    Profile 69329400 27188000 1506598 4506600 18 53934995 11793495 := by
  constructor <;> decide

theorem Scale.grid_price (s : Scale t x) (prior : Prior Q 1195220 4195244)
    (floor : Q ≤ t) :
    ∀ u ≥ t^22, CoveredProducts (2^(t^27118764)) (t^66000000)
      (2^(t^66000000*u^1195245)) (fineBits (t^66000000) (t^22) 1195245 u) := by
  have big := s.big
  have lo := Nat.le_self_pow (by decide : (22:ℕ) ≠ 0) t
  have eq : (t^22)^3000000=t^66000000 := by rw [← pow_mul]
  refine fineBits_cover (D:=3000000) (G:=1195244) (by omega)
    (by omega) (by decide) (by rw [eq]; omega) ?_ eq.ge
  intro y hy E _ _ _ _ W C d num packed cover
  have u := prior (t^22) (floor.trans lo) y hy W C
  rw [← pow_mul t 22 1195220] at u
  apply u d num packed
  have len : 2^(t^(22*1195220)) ≤ (2:ℕ)^(t^27118764) :=
    Nat.pow_le_pow_right (by decide) (s.up (by decide))
  intro X hx
  obtain ⟨Y,hy,z⟩ := cover _ (pow_subset_pow_right (mem_insert_self _ _) len hx)
  exact ⟨Y,hy,z.trans (precision_shrink (by positivity) len)⟩

theorem Scale.total (s : Scale t x) :
    (t^66000000*(2*(t^22)^1195245)*t^3409405+x^16*t^69329400)*
      cardRate x^1810000 < t^96517380 := by
  have a := s.group_price
  rw [← pow_add t 69329400] at a
  have b : x^16*t^69329400 ≤ t^(69329400+27187900) := by
    rw [mul_comm,pow_add]
    exact Nat.mul_le_mul_left _ ((s.small (by decide)).trans (Nat.le_self_pow (by decide) _))
  exact (power_mul (s.add a b) s.toBase.runway_quota.1).trans_lt (s.lt (by decide))

theorem Scale.rich_grid (s : Scale t x) :
    4*cardRate x^1810000*(x^16*t^69329400) ≤ t^96517380 := by
  have h : x^16 ≤ t^1 := by rw [pow_one]; exact s.small (by decide)
  exact s.raise (power_mul s.toBase.runway_quota.2 (power_mul h (le_refl _))) (by decide)

end Runway

end Front
end BGT.Gap.Power.Rotations
