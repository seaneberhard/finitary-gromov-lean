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

variable {K₁ h₁ J₁ p₁ z₁ : ℕ}

namespace Summand

set_option exponentiation.threshold 25000000
variable {t e i l d q k a b c r j u h : ℕ} {x y z : ℝ}


theorem pinch_price (big : 6000001 ≤ t) (lo : k ≤ 3000001) :
    power t k*(2*(tower t 766220)⁻¹) ≤ 1/2 ∧
    2*(tower t 766230)⁻¹+4*power t k*(tower t 766220)⁻¹ ≤ (tower t 766210)⁻¹ := by
  have h := pay big (by omega : k ≤ 25000000) (by norm_num : (8:ℝ) ≤ 80000)
    (by decide : 4 < 766220) (by decide : 766210 < 766220)
  have v := tower_fraction big (by decide : 3 < 766230) (by decide : 766210 < 766230)
    (tower_up big 3 (by decide) (by norm_num : (4:ℝ) ≤ 80000))
  constructor
  · linarith only [h,unit big (by decide : 2 ≤ 766210)]
  linarith only [h,v]

theorem gap_eq (t : ℕ) : invPower (t^3000001) 5 = invPower t 15000005 := by
  unfold invPower power
  rw [← pow_mul]

theorem gap_slack (big : 6000001 ≤ t) :
    wordEps (t^765930) ≤ invPower (t^3000001) 5 := by
  rw [gap_eq,invPower,← one_div]
  change (tower t 765930)⁻¹ ≤ _
  rw [← one_div]
  exact one_div_le_one_div_of_le (power_pos big 15000005) (scaled_polynomial_le_tower big
    (by decide : 15000005 ≤ 25000000) 765930 (by decide))

theorem Parameters.budget (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) :
    SummandBudget t e i K₁ h₁ J₁ p₁ d (t^a) (t^766300) (t^(h₁+4-i)) (tower t 766230)⁻¹
      (tower t 766190)⁻¹ (tower t 766210)⁻¹ (tower t 766220)⁻¹
        (power t (a+1)) (invPower t 15000005) (invPower t 11000000) := by
  have b := s.big
  have bounds := s.ranges
  obtain ⟨pinch,price⟩ := pinch_price b (by omega : h₁+4-i ≤ 3000001)
  refine ⟨(unit b (by decide : 2 ≤ 766230)).trans_lt (by norm_num),s.trace,s.trim,s.cost,
    s.mass,invPower_pos b _,s.range,s.population,s.fit,pinch,price,(inv_pos.mpr (tower_pos _ _)).le,
    wordEps_mono (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 766190 ≤ 766210)),?_,
    wordEps_mono (step b (by decide) (by decide)),s.labels.1,
    le_rfl,?_,?_,?_,gap_slack b,s.test,s.labels.2,?_,?_,s.hi⟩
  · rw [tower_nat]
    exact tower_fraction b (by decide) (by decide) le_rfl
  · have := s.span
    exact (step b (by omega : a < e) (by decide)).trans s.low
  · exact (unit b (by decide)).trans (by norm_num)
  · linarith only [unit b (by decide : 2 ≤ 766190)]
  · have := s.stop
    omega
  · have := s.lo
    exact (Nat.pow_le_pow_right (by omega) (by omega)).trans s.low

end Summand

end Sketch
end BGT.Gap.Power.Rotations
