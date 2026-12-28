/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.PairedFinish

/-! The improved bound pays for all free summands at the next dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch ShortProbes
set_option exponentiation.threshold 400000000

namespace TwoWindow

variable {Q t x y : ℕ}

theorem profile :
    Profile 70688800 27188000 1506598 4506600 18 53934995 10434095 := by
  constructor <;> decide

theorem Scale.grid_price (s : Scale t x) (prior : Prior Q 1176471 4176495)
    (floor : Q ≤ t) :
    ∀ u ≥ t^23, CoveredProducts (2^(t^27118764)) (t^69000000)
      (2^(t^69000000*u^1176496)) (fineBits (t^69000000) (t^23) 1176496 u) := by
  have big := s.big
  have lo := Nat.le_self_pow (by decide : (23:ℕ) ≠ 0) t
  have eq : (t^23)^3000000=t^69000000 := by rw [← pow_mul]
  refine fineBits_cover (D:=3000000) (G:=1176495) (by omega)
    (by omega) (by decide) (by rw [eq]; omega) ?_ eq.ge
  intro y hy E _ _ _ _ W C d num packed cover
  have u := prior (t^23) (floor.trans lo) y hy W C
  rw [← pow_mul t 23 1176471] at u
  apply u d num packed
  have len : 2^(t^(23*1176471)) ≤ (2:ℕ)^(t^27118764) :=
    Nat.pow_le_pow_right (by decide) (s.up (by decide))
  intro X hx
  obtain ⟨Y,hy,z⟩ := cover _ (pow_subset_pow_right (mem_insert_self _ _) len hx)
  exact ⟨Y,hy,z.trans (precision_shrink (by positivity) len)⟩

theorem Scale.total (s : Scale t x) :
    (t^69000000*(2*(t^23)^1176496)*t^1768805+x^16*t^70688800)*
      cardRate x^1840000 < t^97876780 := by
  have a := s.group_price
  rw [← pow_add t 70688800] at a
  have b : x^16*t^70688800 ≤ t^(70688800+27187900) := by
    rw [mul_comm,pow_add]
    exact Nat.mul_le_mul_left _ ((s.small (by decide)).trans (Nat.le_self_pow (by decide) _))
  exact (power_mul (s.add a b) s.toBase.paired_quota.1).trans_lt (s.lt (by decide))

theorem Scale.rich_grid (s : Scale t x) :
    4*cardRate x^1840000*(x^16*t^70688800) ≤ t^97876780 := by
  have h : x^16 ≤ t^1 := by rw [pow_one]; exact s.small (by decide)
  exact s.raise (power_mul s.toBase.paired_quota.2 (power_mul h (le_refl _))) (by decide)

end TwoWindow

end Front
end BGT.Gap.Power.Rotations
