/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandBudget
public import PowerGap.JetRoom
public import PowerGap.PulseMargins
public import PowerGap.PairBudget

/-! Separate the dimension bounds from the calculations with tower scales. -/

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


structure Parameters (t e i d a : ℕ) : Prop where
  big : 600001 ≤ t
  lo : 279000 ≤ e
  low : t^e ≤ d
  high : d ≤ t^(e+1)
  hi : d ≤ t^300001
  start : 20 ≤ i
  stop : i ≤ 36290
  span : a+58701 ≤ e

theorem step (big : 600001 ≤ t) (le : k < j) (num : i ≤ 600001) :
    i*t^k ≤ t^j := by
  refine (Nat.mul_le_mul_right _ (num.trans big)).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) le

theorem cap (big : 600001 ≤ t) (dim : d ≤ t^300001) :
    (d:ℝ) ≤ tower t 3 :=
  (Nat.cast_le.mpr dim).trans (polynomial_le_tower big (by decide) _ (by decide))

theorem pay (big : 600001 ≤ t) (le : k ≤ 10000000) (num : x ≤ 80000)
    (large : 4 < j) (room : i < j) :
    x*power t k*(tower t j)⁻¹ ≤ (tower t i)⁻¹ :=
  tower_fraction big large room (tower_times big (tower_up big 3 (by decide) num)
    (polynomial_le_tower big le 3 (by decide)) (by decide) (by decide) (Nat.cast_nonneg _))

theorem unit (big : 600001 ≤ t) (h : 2 ≤ k) : (tower t k)⁻¹ ≤ 1/80000 := by
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (tower_big big k h)

theorem tower_nat (t k : ℕ) : ((2^(t^k):ℕ):ℝ) = tower t k := by
  rw [tower,Nat.cast_pow,Nat.cast_ofNat]

end Summand

end Sketch
end BGT.Gap.Power.Rotations
