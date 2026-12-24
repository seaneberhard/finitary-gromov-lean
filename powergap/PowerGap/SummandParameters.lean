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

variable {K₁ h₁ J₁ p₁ z₁ : ℕ}

namespace Summand

set_option exponentiation.threshold 25000000
variable {t e i l d q k a b c r j u h : ℕ} {x y z : ℝ}


structure Parameters (t e i d a K₁ h₁ J₁ p₁ z₁ : ℕ) : Prop where
  big : 6000001 ≤ t
  lo : 1512396 ≤ e
  low : t^e ≤ d
  high : d ≤ t^(e+1)
  hi : d ≤ t^3000001
  start : 20 ≤ i
  stop : i ≤ 311557
  span : 2*a+K₁+2 ≤ 2*e
  ranges : i ≤ h₁ ∧ h₁ ≤ K₁ ∧ K₁ ≤ 766030
  mass : 384*d*p₁ < t^(e-h₁)*t^K₁
  reserve : 3000013 ≤ e+J₁-i
  fee : e+J₁-i < e+z₁

theorem step (big : 6000001 ≤ t) (le : k < j) (num : i ≤ 6000001) :
    i*t^k ≤ t^j := by
  refine (Nat.mul_le_mul_right _ (num.trans big)).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) le

theorem scaled_polynomial_le_tower (big : 6000001 ≤ t) (l : k ≤ 25000000) (j : ℕ) (large : 3 ≤ j) :
    (↑(t^k:ℕ):ℝ) ≤ tower t j := by
  have tp : 1 ≤ t := by omega
  have room : k ≤ t^2 := by
    exact l.trans ((by decide : 25000000 ≤ (6000001:ℕ)^2).trans (Nat.pow_le_pow_left big 2))
  have b : t^k ≤ (2:ℕ)^(t^j) := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le k).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ room).trans
      ((pow_succ' t 2).symm.le.trans (Nat.pow_le_pow_right tp large)))
  unfold tower
  exact_mod_cast b

theorem cap (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    (d:ℝ) ≤ tower t 3 :=
  (Nat.cast_le.mpr dim).trans (scaled_polynomial_le_tower big (by decide) _ (by decide))

theorem pay (big : 6000001 ≤ t) (le : k ≤ 25000000) (num : x ≤ 80000)
    (large : 4 < j) (room : i < j) :
    x*power t k*(tower t j)⁻¹ ≤ (tower t i)⁻¹ :=
  tower_fraction big large room (tower_times big (tower_up big 3 (by decide) num)
    (scaled_polynomial_le_tower big le 3 (by decide)) (by decide) (by decide) (Nat.cast_nonneg _))

theorem unit (big : 6000001 ≤ t) (h : 2 ≤ k) : (tower t k)⁻¹ ≤ 1/80000 := by
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (tower_big big k h)

theorem tower_nat (t k : ℕ) : ((2^(t^k):ℕ):ℝ) = tower t k := by
  rw [tower,Nat.cast_pow,Nat.cast_ofNat]

end Summand

end Sketch
end BGT.Gap.Power.Rotations
