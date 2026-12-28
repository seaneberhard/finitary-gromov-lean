/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.RampPrice

/-! Length and precision for the next use of the direct sum estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch ShortProbes
set_option exponentiation.threshold 400000000

namespace Relay

variable {Q t x y : ℕ}

theorem Scale.products (s : Scale t x) :
    wordRate x^1715000*2^(t^27118764)*t^3539585 ≤ ((2:ℕ)^(t^27118764))^2 ∧
    2*wordRate x^1715000 ≤ ((2:ℕ)^(t^27118764))^2 := by
  have h := s.big
  have t₀ : 2 ≤ t^3539585 := s.two.trans (Nat.le_self_pow (by decide) t)
  have small : wordRate x^1715000*t^3539585 ≤ (2:ℕ)^(t^27118764) := by
    refine le_trans (Nat.mul_le_mul s.toBase.relay_overhead
      (s.toBase.height (by omega : 3539585 ≤ t))) ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide)
      (s.raise (s.add (le_refl _) (s.up (by decide : 2 ≤ 6))) (by decide))
  constructor
  · rw [mul_right_comm,sq]
    exact Nat.mul_le_mul_right _ small
  rw [mul_comm]
  exact ((Nat.mul_le_mul_left _ t₀).trans small).trans (Nat.le_self_pow (by decide) _)

theorem Scale.grid (s : Scale t x) (prior : Prior Q 1285715 4285740)
    (floor : Q ≤ t) :
    Grid x (t^66459580) (8*t^27118765) (t^93647560) (period t)
      (t^3539585) (t^63000000) (2^(t^27118764)) (t^21) 3000000
      1285741 1715000 ((2^(t^27118764))^2) 16000000
      (((period t:ℝ)^12)⁻¹) (((period t:ℝ)^4)⁻¹) := by
  have b := s.toBase
  have h := b.big
  have t₀ := Nat.le_self_pow (by decide : (21:ℕ) ≠ 0) t
  have a := b.span_p profile
  obtain ⟨_,pwr,time⟩ := a.time_fit
  obtain ⟨fine_p,short,eps,room,slack,small⟩ := a.precise (s.up (by decide : 3539585 ≤ 66459580))
  have endpt : (t^66459580)^3 < (t^21/2)^16000000*t^93647560 :=
    (b.endpt_p profile).trans_le (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Nat.div_le_div_right (s.up (by decide : 18 ≤ 21))) _))
  obtain ⟨prod,reach⟩ := s.products
  exact ⟨a.params,pwr,fine_p,time,short,eps,room,by positivity,b.steps_p 1506598 18,
    endpt,prod,reach,slack,small,by rw [← pow_mul],s.grid_price prior floor,
    by decide,by decide,by omega,by omega,b.relay_quota.2,s.rich_grid,s.total⟩

end Relay

end Front
end BGT.Gap.Power.Rotations
