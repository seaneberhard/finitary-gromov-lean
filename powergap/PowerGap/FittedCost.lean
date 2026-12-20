/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TwinCost

/-! Variance budget for the projected reduced states. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

set_option exponentiation.threshold 25000000
variable {j t m l u : ℕ} {d r x : ℝ}

theorem fitted_cost (big : 6000001 ≤ t) (low : 9000 ≤ u)
    (dp : 0 < d) (dim : d ≤ power t 3000001) (cut : r^2 ≤ d*power t (u-600))
    (xp : 0 ≤ x) (ratio : x ≤ (power t u)⁻¹) :
    2*(2*x*(((42*10^9)*d+4000*r^2)/d^2) + 2*x^336) ≤
      (power t 3000521)⁻¹ * samplingScale (power t 3000001) d := by
  have w : ((42*10^9)*d+4000*r^2)/d^2 * d ≤ (44*10^9) * power t (u-600) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),sq,mul_assoc,← mul_assoc]
    nlinarith only [cut,dp,mul_le_mul_of_nonneg_left (power_one big (u-600)) dp.le]
  have p := power_pos big u
  have s := power_pos big 520
  have a : 8*x*(((42*10^9)*d+4000*r^2)/d^2)*d*power t 520 ≤ 1 := by
    have y : (8*(44*10^9):ℝ)*power t (u-600)*power t 520 ≤ power t u := by
      rw [mul_assoc,power_mul]
      exact power_gain_two big (by omega) (by norm_num)
    calc
      _ = x * (8*(((42*10^9)*d+4000*r^2)/d^2 * d)*power t 520) := by ring
      _ ≤ (power t u)⁻¹ * (8*((44*10^9)*power t (u-600))*power t 520) :=
        mul_le_mul ratio (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w
          (by norm_num)) s.le) (by positivity) (by positivity)
      _ ≤ 1 := by rw [← mul_assoc (8:ℝ),inv_mul_le_iff₀ p,mul_one]; exact y
  have b : 8*x^336*d*power t 520 ≤ 1 := by
    have y : 8*power t 3000001*power t 520 ≤ (power t u)^336 := by
      rw [mul_assoc,power_mul,slot_power]
      exact power_gain big (by omega) (by norm_num)
    calc
      _ = x^336*(8*d*power t 520) := by ring
      _ ≤ ((power t u)⁻¹)^336*(8*power t 3000001*power t 520) :=
        mul_le_mul (pow_le_pow_left₀ xp ratio 336)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dim
            (by norm_num)) s.le) (by positivity) (by positivity)
      _ ≤ 1 := by rw [inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]; exact y
  have e : (power t 3000521)⁻¹ * samplingScale (power t 3000001) d * d * power t 520 = 1 := by
    rw [samplingScale,mul_assoc _ (_/_),div_mul_cancel₀ _ dp.ne',mul_assoc,power_mul,
      inv_mul_cancel₀ (power_pos big _).ne']
  apply le_of_mul_le_mul_right _ (show 0 < d*power t 520 by positivity)
  rw [← mul_assoc,← mul_assoc _ d,e]
  linarith only [a,b]

end Sketch
end BGT.Gap.Power.Rotations
