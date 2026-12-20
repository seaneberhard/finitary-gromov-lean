/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SphericalCode

/-! Numerical cost of the one-sided code when the ambient real dimension is at most t^6000002. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open MeasureTheory Metric
open scoped ENNReal
variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v z : E} {a θ : ℝ} {s : Finset I} {f : I → E}

variable [FiniteDimensional ℝ E]

set_option exponentiation.threshold 25000000
variable {t m n : ℕ}

theorem exp_to_two {x : ℝ} (a : 2*x ≤ (n:ℝ)) : Real.exp x ≤ 2^n := by
  have g : (1:ℝ)/2 ≤ log 2 := by
    linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [← Real.exp_log (by norm_num : (0:ℝ) < 2),← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by linarith only [a,mul_le_mul_of_nonneg_left g (Nat.cast_nonneg n)])

theorem code_estimate (big : 6000001 ≤ t) (size : m ≤ t^6000002) :
    3*(invPower t 33)⁻¹*(1+64*invPower t 33)^m ≤ 2^(t^5999972) := by
  have pos := invPower_pos big 33
  have a : (m:ℝ) * invPower t 33 ≤ power t 5999969 := by
    rw [invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos big _),power_mul]
    unfold power
    exact_mod_cast size
  have cost : 2*(3*power t 33 + (m:ℝ)*(64*invPower t 33)) ≤ power t 5999972 := by
    linarith only [a,power_mono big (by decide : 33 ≤ 5999969),
      power_gain big (by decide : 5999969 < 5999972) (by norm_num : (134:ℝ) ≤ 6000001)]
  refine le_trans ?_ (exp_to_two cost)
  rw [Real.exp_add,Real.exp_nat_mul]
  have b : (1+64*invPower t 33)^m ≤ (Real.exp (64*invPower t 33))^m := by
    apply pow_le_pow_left₀ (by positivity)
    rw [add_comm]
    exact Real.add_one_le_exp _
  refine mul_le_mul ?_ b (by positivity) (Real.exp_pos _).le
  rw [invPower,inv_inv]
  linarith only [Real.add_one_le_exp (3*power t 33)]

theorem SmallAngles.price (big : 6000001 ≤ t) (size : finrank ℝ E ≤ t^6000002)
    (h : SmallAngles s f (invPower t 33)) : s.card ≤ 2^(t^5999972) := by
  have e := h.card (invPower_pos big _)
    ((invPower_tiny big (by decide)).trans (by norm_num))
  exact_mod_cast e.trans (code_estimate big size)

end Sketch
end BGT.Gap.Power.Rotations
