/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CadenceFinish
public import PowerGap.FrontPriceGrid

/-! The improved bound pays for all free summands at the next dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch ShortProbes
set_option exponentiation.threshold 400000000

namespace CycleScreen

variable {Q t x y : ℕ}

theorem profile :
    Profile 73407600 27188000 1506598 4506600 18 53934995 7715295 := by
  constructor <;> decide

theorem Scale.span (s : Scale t x) :
    Span x (t^74767000) (t^27118765) (2^(t^27118764)) (2^(t^27118765)) := by
  have a := s.toBase.span_p profile
  have u := s.up (by decide : 73407600 ≤ 74767000)
  have h := s.big
  exact ⟨a.lower.trans u,s.high.trans (Nat.le_self_pow (by decide) _),a.large,
    a.wide.trans u,a.time,(s.toBase.height (by omega : 74767000 ≤ t)).trans
    (Nat.pow_le_pow_right (by decide) (s.up (by decide))),a.factor,a.spare,a.value,a.fee⟩

theorem Scale.endpt (s : Scale t x) :
    (t^74767000)^3 < (t^18/2)^16000000*t^101954980 := by
  have lo := s.big
  have a : t^16 ≤ t^18/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    exact (Nat.mul_le_mul_left _ (by omega : 2 ≤ t)).trans
      ((pow_succ t 16).symm.le.trans (s.up (by decide)))
  have c : (t^74767000)^3 < (t^16)^16000000 := by
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_lt_pow_right (by omega) (by decide)
  exact c.trans_le ((Nat.pow_le_pow_left a _).trans (Nat.le_mul_of_pos_right _ (by positivity)))

theorem Scale.grid_price (s : Scale t x) (prior : Prior Q 1111112 4111134)
    (floor : Q ≤ t) :
    ∀ u ≥ t^18, CoveredProducts (2^(t^27118764)) (t^73200006)
      (2^(t^73200006*u^1506209)) (fineBits (t^73200006) (t^18) 1506209 u) := by
  have big := s.big
  have lo := Nat.le_self_pow (by decide : (18:ℕ) ≠ 0) t
  have eq : (t^18)^4066667=t^73200006 := by rw [← pow_mul]
  refine fineBits_cover (D:=4066667) (G:=1506208) (by omega)
    (by omega) (by decide) (by rw [eq]; omega) ?_ eq.ge
  intro y hy E _ _ _ _ W C
  let v := t^18
  have vp : 120000000 ≤ v := (by omega : 120000000 ≤ t).trans lo
  have vy : v ≤ y := hy
  have ypos : 0 < y := by omega
  have main : v^3000000 ≤ v^4066667 := Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨z,hz,low,high⟩ := round_grid vp (le_refl _) (by decide) (by decide) main
  have z₀ : 0 < v := by omega
  have len : z^1111112 ≤ v^1506208 := grid_lower z₀ (by decide) high (by decide)
  have len' : z^1111112 ≤ t^27118764 := by
    refine len.trans ?_
    unfold v
    rw [← pow_mul]
    exact s.up (by decide)
  have num : z^(4111134+4) ≤ v^(4066667+1506208+4) :=
    grid_lower z₀ (by decide) high (by decide)
  have num' := num.trans (Nat.pow_le_pow_left vy _)
  obtain ⟨r,r₀,price,cap⟩ := Fractional.round (by decide)
    (by omega : 2*(4111134+4)+1 ≤ z) num'
  have cap' : r^(4111134+4) ≤ y^(4066667+1506208+4+1) := by
    rw [pow_succ' y (4066667+1506208+4)]
    exact cap.trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ y))
  have cost : r^4111134 ≤ y^(4066667+1506208) := grid_lower ypos (by decide) cap' (by decide)
  exact cover_weaken (prior z ((floor.trans lo).trans hz) r r₀)
    (by positivity) (Nat.pow_le_pow_right (by decide) len') low cost price W C

theorem Scale.total (s : Scale t x) :
    (t^73200006*(2*(t^18)^1506209)*t^1643004+x^16*t^74767000)*
      cardRate x^2570000 < t^101954980 := by
  have a := s.group_price
  rw [← pow_add t 74767000] at a
  have b : x^16*t^74767000 ≤ t^(74767000+27187900) := by
    rw [mul_comm,pow_add]
    exact Nat.mul_le_mul_left _ ((s.small (by decide)).trans (Nat.le_self_pow (by decide) _))
  exact (power_mul (s.add a b) s.toBase.cadence_quota.1).trans_lt (s.lt (by decide))

theorem Scale.rich_grid (s : Scale t x) :
    4*cardRate x^2570000*(x^16*t^74767000) ≤ t^101954980 := by
  have h : x^16 ≤ t^1 := by rw [pow_one]; exact s.small (by decide)
  exact s.raise (power_mul s.toBase.cadence_quota.2 (power_mul h (le_refl _))) (by decide)

end CycleScreen

end Front
end BGT.Gap.Power.Rotations
