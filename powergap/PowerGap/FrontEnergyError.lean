/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontEnergyPrecision

/-! A scale proportional to the current score covers all error terms. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}


def scoreFee (t : ℕ) (a : ℝ) := a*invPower t 20000

theorem score_values (big : 120000000 ≤ t) (low : invPower t 90000000 ≤ a)
    (hi : a ≤ 1) :
    0 < scoreFee t a ∧ scoreFee t a ≤ 1 ∧ 10*scoreFee t a ≤ a ∧
    invPower t 100000000 ≤ scoreFee t a ∧ 2*gridTheta t ≤ scoreFee t a ∧
    16*(invPower t 50000*a+(tower t 20000)⁻¹) ≤ scoreFee t a ∧
    320000*scoreFee t a ≤ a*invPower t 1000 := by
  have h : 6000001 ≤ t := by omega
  have ap := (invPower_pos h _).trans_le low
  have p := invPower_pos h 20000
  have l : invPower t 100000000 ≤ a*invPower t 20000 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right low p.le)
    rw [invPower_mul];exact invPower_mono h (by decide)
  have m : 10*(a*invPower t 20000) ≤ a := by
    rw [mul_left_comm]
    exact mul_le_of_le_one_right ap.le
      (by linarith only [invPower_tiny h (by decide : 1 ≤ 20000)])
  obtain ⟨c,d⟩ := energy_noise big
  unfold scoreFee
  refine ⟨mul_pos ap p,by linarith only [m,hi],m,l,d.trans l,?_,?_⟩
  · have e := invPower_gain h (by decide : 20000 < 50000)
      (by norm_num : (32:ℝ) ≤ 6000001)
    linarith only [mul_le_mul_of_nonneg_left e ap.le,c.trans l]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (invPower_gain h (by decide) (by norm_num)) ap.le

end Front
end BGT.Gap.Power.Rotations
