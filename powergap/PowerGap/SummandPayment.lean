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
    power t k*(2*(tower t 122590)⁻¹) ≤ 1/2 ∧
    2*(tower t 122600)⁻¹+4*power t k*(tower t 122590)⁻¹ ≤ (tower t 122580)⁻¹ := by
  have h := pay big (by omega : k ≤ 10000000) (by norm_num : (8:ℝ) ≤ 80000)
    (by decide : 4 < 122590) (by decide : 122580 < 122590)
  have v := tower_fraction big (by decide : 3 < 122600) (by decide : 122580 < 122600)
    (tower_up big 3 (by decide) (by norm_num : (4:ℝ) ≤ 80000))
  constructor
  · linarith only [h,unit big (by decide : 2 ≤ 122580)]
  linarith only [h,v]

theorem gap_eq (t : ℕ) : invPower (t^300001) 5 = invPower t 1500005 := by
  unfold invPower power
  rw [← pow_mul]

theorem gap_slack (big : 600001 ≤ t) :
    wordEps (t^120000) ≤ invPower (t^300001) 5 := by
  rw [gap_eq,invPower,← one_div]
  change (tower t 120000)⁻¹ ≤ _
  rw [← one_div]
  exact one_div_le_one_div_of_le (power_pos big 1500005) (polynomial_le_tower big
    (by decide : 1500005 ≤ 10000000) 120000 (by decide))

theorem Parameters.budget (s : Parameters t e i d a) :
    SummandBudget t e i d (t^a) (t^122670) (t^(122254-i)) (tower t 122600)⁻¹
      (tower t 122560)⁻¹ (tower t 122580)⁻¹ (tower t 122590)⁻¹
        (power t (a+1)) (invPower t 1500005) (invPower t 1100000) := by
  have b := s.big
  obtain ⟨pinch,price⟩ := pinch_price b (by omega : 122254-i ≤ 300001)
  refine ⟨(unit b (by decide : 2 ≤ 122600)).trans_lt (by norm_num),s.trace,s.trim,s.cost,
    s.cover,invPower_pos b _,s.range,s.population,s.fit,pinch,price,(inv_pos.mpr (tower_pos _ _)).le,
    wordEps_mono (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 122560 ≤ 122580)),?_,
    wordEps_mono (step b (by decide) (by decide)),s.labels.1,
    Nat.pow_le_pow_right (by omega) (by omega),?_,gap_slack b,s.test,s.labels.2,?_,?_,s.hi,s.lo,?_⟩
  · rw [tower_nat]
    exact tower_fraction b (by decide) (by decide) le_rfl
  · linarith only [unit b (by decide : 2 ≤ 122560)]
  · have := s.stop
    omega
  · have := s.lo
    exact (Nat.pow_le_pow_right (by omega) (by omega)).trans s.low
  have := s.stop
  omega

end Summand

end Sketch
end BGT.Gap.Power.Rotations
