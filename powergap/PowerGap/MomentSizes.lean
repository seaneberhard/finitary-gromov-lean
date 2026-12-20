/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MeanSquare

/-! The aggregate error up to the adaptive degree and the first moment get separate precision budgets. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t : ℕ} {d r : ℝ}

theorem test_orders (big : 6000001 ≤ t) (d : ℕ) :
    10*t^(powerLength t d+6) + 17 ≤ momentOrder t d := by
  have p : 1 ≤ t^(powerLength t d+6) := Nat.one_le_pow _ _ (by omega)
  have e : 27*t^(powerLength t d+6) ≤ t^(powerLength t d+6+1) := by
    rw [pow_succ' t (powerLength t d+6)]
    exact Nat.mul_le_mul_right _ (by omega)
  exact le_trans (by omega : 10*t^(powerLength t d+6) + 17 ≤ 27*t^(powerLength t d+6))
    (e.trans (Nat.pow_le_pow_right (by omega) (by omega)))

theorem square_loss {l : ℝ} :
    2*(2*(4*(l*(1024*l^2*(r+1)*d⁻¹)))) * l ≤
      16384*l^4*(r+1)*d⁻¹ := by
  exact le_of_eq (by ring)

theorem moment_sample_cost (big : 6000001 ≤ t)
    {i s h : ℕ} {d r : ℝ} (hi : power t i ≤ d) (lo : r ≤ power t 0)
    (room : h*4+s*2 < i) :
    ((power t s)^2*power t h) * (2*(2*(4*(power t h*(1024*power t h^2*(r+1)*d⁻¹))))) ≤
      1/2 := by
  have p := (power_pos big _).trans_le hi
  have u : r+1 ≤ 2 := by
    simp only [power,pow_zero,Nat.cast_one] at lo
    linarith only [lo]
  have hp := power_pos big h
  have sp := power_pos big s
  have a : (power t h)^4 = power t (h*4) := by simp only [power,Nat.cast_pow,pow_mul]
  have b : (power t s)^2 = power t (s*2) := by simp only [power,Nat.cast_pow,pow_mul]
  have w := power_gain big room (by norm_num : (65536:ℝ) ≤ 6000001)
  rw [← power_mul,← a,← b] at w
  apply le_of_mul_le_mul_right _ p
  simp only [mul_assoc,inv_mul_cancel₀ p.ne',mul_one]
  linarith only [w,hi,mul_le_mul_of_nonneg_left u
    (show 0 ≤ 32768*(power t h)^4*(power t s)^2 by positivity)]

theorem read_price (big : 6000001 ≤ t) {u : ℝ} {s L : ℕ}
    (h : ((power t s)^2*(L:ℝ))*u ≤ 1) :
    u*(L:ℝ) ≤ ((power t s)⁻¹)^2 := by
  rw [inv_pow,← one_div,le_div_iff₀ (pow_pos (power_pos big _) 2)]
  exact le_trans (le_of_eq (by ring)) h

end Sketch
end BGT.Gap.Power.Rotations
