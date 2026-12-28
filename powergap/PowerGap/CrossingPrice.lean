/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CrossingFinish
public import PowerGap.FrontPriceGrid

/-! The improved bound pays for all free summands at the next dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch ShortProbes
set_option exponentiation.threshold 400000000

namespace DoubleScreen

variable {Q t x y : ℕ}

theorem profile :
    Profile 73407600 27188000 1506598 4506600 18 53934995 7715295 := by
  constructor <;> decide

theorem Scale.grid_price (s : Scale t x) (prior : Prior Q 1153847 4153870)
    (floor : Q ≤ t) :
    ∀ u ≥ t^18, CoveredProducts (2^(t^27118764)) (t^70480008)
      (2^(t^70480008*u^1506025)) (fineBits (t^70480008) (t^18) 1506025 u) := by
  have big := s.big
  have lo := Nat.le_self_pow (by decide : (18:ℕ) ≠ 0) t
  have eq : (t^18)^3915556=t^70480008 := by rw [← pow_mul]
  refine fineBits_cover (D:=3915556) (G:=1506024) (by omega)
    (by omega) (by decide) (by rw [eq]; omega) ?_ eq.ge
  intro y hy E _ _ _ _ W C
  let v := t^18
  have vp : 120000000 ≤ v := (by omega : 120000000 ≤ t).trans lo
  have vy : v ≤ y := hy
  have ypos : 0 < y := by omega
  have main : v^3000000 ≤ v^3915556 := Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨z,hz,low,high⟩ := round_grid vp (le_refl _) (by decide) (by decide) main
  have z₀ : 0 < v := by omega
  have len : z^1153847 ≤ v^1506024 := grid_lower z₀ (by decide) high (by decide)
  have len' : z^1153847 ≤ t^27118764 := by
    refine len.trans ?_
    unfold v
    rw [← pow_mul]
    exact s.up (by decide)
  have num : z^(4153870+4) ≤ v^(3915556+1506024+4) :=
    grid_lower z₀ (by decide) high (by decide)
  have num' := num.trans (Nat.pow_le_pow_left vy _)
  obtain ⟨r,r₀,price,cap⟩ := Fractional.round (by decide)
    (by omega : 2*(4153870+4)+1 ≤ z) num'
  have cap' : r^(4153870+4) ≤ y^(3915556+1506024+4+1) := by
    rw [pow_succ' y (3915556+1506024+4)]
    exact cap.trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ y))
  have cost : r^4153870 ≤ y^(3915556+1506024) := grid_lower ypos (by decide) cap' (by decide)
  exact cover_weaken (prior z ((floor.trans lo).trans hz) r r₀)
    (by positivity) (Nat.pow_le_pow_right (by decide) len') low cost price W C

theorem Scale.total (s : Scale t x) :
    (t^70480008*(2*(t^18)^1506025)*t^3003606+x^16*t^73407600)*
      cardRate x^2410000 < t^100595580 := by
  have a := s.group_price
  rw [← pow_add t 73407600] at a
  have b : x^16*t^73407600 ≤ t^(73407600+27187900) := by
    rw [mul_comm,pow_add]
    exact Nat.mul_le_mul_left _ ((s.small (by decide)).trans (Nat.le_self_pow (by decide) _))
  exact (power_mul (s.add a b) s.toBase.crossing_quota.1).trans_lt (s.lt (by decide))

theorem Scale.rich_grid (s : Scale t x) :
    4*cardRate x^2410000*(x^16*t^73407600) ≤ t^100595580 := by
  have h : x^16 ≤ t^1 := by rw [pow_one]; exact s.small (by decide)
  exact s.raise (power_mul s.toBase.crossing_quota.2 (power_mul h (le_refl _))) (by decide)

end DoubleScreen

end Front
end BGT.Gap.Power.Rotations
