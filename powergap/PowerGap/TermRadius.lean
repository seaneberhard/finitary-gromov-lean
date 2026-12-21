/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermBit

/-! The two polynomial separations both fit into the scalar neighbourhood. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 120000000
variable {u t d e k j i l n w a b : ℕ} {x y : ℝ}


theorem terminal_radius (big : 6000001 ≤ u) :
    4*termE u 889000+4*invPower (u^18000000) 5 ≤ invPower u 72000000 ∧
    4*termE u 889500+invPower (u^18000000) 5 ≤ invPower (u^17000000) 5 ∧
    2*(4*termE u 904180)+invPower (u^17000000) 5 ≤ invPower u 72000000 ∧
    termE u 894000+invPower (u^17000000) 5 ≤ invPower u 72000000 := by
  rw [terminal_metric,terminal_metric]
  have a := termE_power big (by decide : 90000000 ≤ 120000000) (by decide : 4 ≤ 889000)
  have b := invPower_gain big (by decide : 85000000 < 90000000)
    (by norm_num : (100:ℝ) ≤ 6000001)
  have c := invPower_gain big (by decide : 72000000 < 85000000)
    (by norm_num : (100:ℝ) ≤ 6000001)
  have p := termE_pos u 889000
  have v := termE_mono big (by decide : 889000 ≤ 889500)
  have w := termE_mono big (by decide : 889000 ≤ 904180)
  have z := termE_mono big (by decide : 889000 ≤ 894000)
  change 4*termE u 889000+4*invPower u 90000000 ≤ invPower u 72000000 ∧
    4*termE u 889500+invPower u 90000000 ≤ invPower u 85000000 ∧
    2*(4*termE u 904180)+invPower u 85000000 ≤ invPower u 72000000 ∧
    termE u 894000+invPower u 85000000 ≤ invPower u 72000000
  constructor <;> [skip;constructor <;> [skip;constructor]] <;>
    linarith only [a,b,c,p,v,w,z]

end Sketch
end BGT.Gap.Power.Rotations
