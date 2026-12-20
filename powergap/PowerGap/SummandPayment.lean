/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandScale
public import PowerGap.SummandPopulation

/-! Pay for simultaneous correction before taking words. The subsequent errors are still within the fine packing radius. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Summand

set_option exponentiation.threshold 4000000
variable {t e i l d q k a b c r j u h : ℕ} {x y z : ℝ}


theorem pinch_price (big : 600001 ≤ t) (lo : k ≤ 300001) :
    power t k*(2*(tower t 117590)⁻¹) ≤ 1/2 ∧
    2*(tower t 117600)⁻¹+4*power t k*(tower t 117590)⁻¹ ≤ (tower t 117580)⁻¹ := by
  have h := pay big (by omega : k ≤ 10000000) (by norm_num : (8:ℝ) ≤ 80000)
    (by decide : 4 < 117590) (by decide : 117580 < 117590)
  have v := tower_fraction big (by decide : 3 < 117600) (by decide : 117580 < 117600)
    (tower_up big 3 (by decide) (by norm_num : (4:ℝ) ≤ 80000))
  constructor
  · linarith only [h,unit big (by decide : 2 ≤ 117580)]
  linarith only [h,v]

theorem gap_eq (t : ℕ) : invPower (t^300001) 5 = invPower t 1500005 := by
  unfold invPower power
  rw [← pow_mul]

theorem gap_slack (big : 600001 ≤ t) :
    wordEps (t^117300) ≤ invPower (t^300001) 5 := by
  rw [gap_eq,invPower,← one_div]
  change (tower t 117300)⁻¹ ≤ _
  rw [← one_div]
  exact one_div_le_one_div_of_le (power_pos big 1500005) (polynomial_le_tower big
    (by decide : 1500005 ≤ 10000000) 117300 (by decide))

theorem Parameters.budget (s : Parameters t e i d a) :
    SummandBudget t e i d (t^a) (t^117670) (t^(117254-i)) (tower t 117600)⁻¹
      (tower t 117560)⁻¹ (tower t 117580)⁻¹ (tower t 117590)⁻¹
        (power t (a+1)) (invPower t 1500005) (invPower t 1100000) := by
  have b := s.big
  obtain ⟨pinch,price⟩ := pinch_price b (by omega : 117254-i ≤ 300001)
  refine ⟨(unit b (by decide : 2 ≤ 117600)).trans_lt (by norm_num),s.trace,s.trim,s.cost,
    s.cover,invPower_pos b _,s.range,s.population,s.fit,pinch,price,(inv_pos.mpr (tower_pos _ _)).le,
    wordEps_mono (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 117560 ≤ 117580)),?_,
    wordEps_mono (step b (by decide) (by decide)),s.labels.1,
    Nat.pow_le_pow_right (by omega) (by omega),?_,gap_slack b,s.test,s.labels.2,?_,?_,s.hi,s.lo,?_⟩
  · rw [tower_nat]
    exact tower_fraction b (by decide) (by decide) le_rfl
  · linarith only [unit b (by decide : 2 ≤ 117560)]
  · have := s.stop
    omega
  · have := s.lo
    exact (Nat.pow_le_pow_right (by omega) (by omega)).trans s.low
  have := s.stop
  omega

end Summand

end Sketch
end BGT.Gap.Power.Rotations
