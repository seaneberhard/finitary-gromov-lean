/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MeanPenalty

/-! Polynomial rewards and penalties fit the comparison of the weak word law. The full squared exponential oscillation is absorbed by the additive error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t k m j q : ℕ} {big : 6000001 ≤ t}

def temp (t : ℕ) := power t 900000

theorem temp_pos (big : 6000001 ≤ t) : 0 < temp t := power_pos big _

theorem temp_one (big : 6000001 ≤ t) : 1 ≤ temp t := power_one big _

theorem temp_le (big : 6000001 ≤ t) (j : ℕ) (l : 3 ≤ j) :
    temp t ≤ tower t j := polynomial_le_tower big (by decide) _ l

theorem temp_dim (dim : m ≤ t^300000) :
    (m:ℝ)^3 ≤ temp t := by
  refine (pow_le_pow_left₀ (by positivity) (Nat.cast_le (α := ℝ) |>.mpr dim) _).trans ?_
  rw [← Nat.cast_pow,← pow_mul]
  exact le_rfl

theorem exp_half_bound : exp (1/2) ≤ 2 := by
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).trans (by norm_num)

theorem temp_fee (big : 6000001 ≤ t) : exp (4*temp t^2) ≤ tower t 2400000 := by
  have f : 8*temp t^2 ≤ power t 2400000 := by
    rw [temp,sq,power_mul]
    exact power_gain big (by decide) (by norm_num)
  refine (exp_le_exp.mpr (show 4*temp t^2 ≤ power t 2400000*(1/2) by linarith only [f])).trans ?_
  rw [power,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_half_bound _

theorem temp_dust (big : 6000001 ≤ t) (k : ℕ) :
    dust big k*exp (2*temp t^2) ≤ slack big k 100*exp (-(2*temp t^2)) := by
  rw [dust,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (slack_pos _ _ _).le
  rw [inv_mul_le_iff₀ (tower_pos _ _),Real.exp_neg,← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _),← Real.exp_add]
  convert temp_fee big using 2
  ring

theorem temp_change (big : 6000001 ≤ t) (k : ℕ) :
    3*temp t^2*(weak big).δ k ≤ slack big k 100/2 := by
  have g : 6*temp t^2 ≤ tower t 100 := by
    have h : 6 ≤ tower t 90 := (by norm_num : (6:ℝ) ≤ 80000).trans (tower_big big _ (by decide))
    refine (mul_le_mul h (pow_le_pow_left₀ (temp_pos big).le (temp_le big 90 (by decide)) 2)
      (sq_nonneg _) (tower_pos _ _).le).trans ?_
    rw [← pow_succ']
    exact tower_raise big (by decide) (by omega)
  rw [slack]
  linarith only [mul_le_mul_of_nonneg_left g (weak_delta big k).le]

theorem exp_tiny {x y ε : ℝ} (p : 0 ≤ ε) (l : ε ≤ 1) (h : x-y ≤ ε/2) :
    exp x ≤ (1+ε)*exp y := by
  rw [← div_le_iff₀ (exp_pos _),← Real.exp_sub]
  refine ((exp_le_exp.mpr h).trans (Real.exp_bound_div_one_sub_of_interval
    (by linarith) (by linarith))).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1-ε/2)]
  nlinarith

end Sketch
end BGT.Gap.Power.Rotations
