/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MeanSquare

/-! Numeric margins for simultaneous testing up to order t^61000. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1200000
variable {t : ℕ} {d r : ℝ}

theorem test_orders (big : 600001 ≤ t) :
    10*t^61000 + 17 ≤ t^61020 := by
  have p : 1 ≤ t^61000 := Nat.one_le_pow _ _ (by omega)
  have e : 27*t^61000 ≤ t^61001 := by
    rw [show 61001 = 61000+1 by decide,pow_succ' t 61000]
    exact Nat.mul_le_mul_right _ (by omega)
  exact le_trans (by omega : 10*t^61000 + 17 ≤ 27*t^61000)
    (e.trans (Nat.pow_le_pow_right (by omega) (by decide)))

theorem square_loss {l : ℝ} :
    2*(2*(4*(l*(1024*l^2*(r+1)*d⁻¹)))) * l ≤
      16384*l^4*(r+1)*d⁻¹ := by
  exact le_of_eq (by ring)

theorem moment_sample_cost (big : 600001 ≤ t)
    (hi : power t 284998 ≤ d) (_rp : 0 ≤ r) (lo : r ≤ power t 0) :
    2*(2*(4*(power t 61000*(1024*power t 61000^2*(r+1)*d⁻¹)))) *
      power t 61000 ≤ ((power t 19250)⁻¹)^2 := by
  have p := (power_pos big _).trans_le hi
  refine square_loss.trans ?_
  have h : r+1 ≤ 2*power t 0 := by linarith only [lo,power_one big 0]
  have l := power_pos big 61000
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 16384*(power t 61000)^4))
    (inv_nonneg.mpr p.le)).trans ?_
  rw [inv_pow,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ p (pow_pos (power_pos big _) _),one_mul]
  refine le_trans ?_ hi
  rw [show (power t 61000)^4 = power t 244000 by
    rw [show 4 = 3+1 by decide,pow_succ,
      show 3 = 2+1 by decide,pow_succ,sq,power_mul,power_mul,power_mul]]
  have e : (power t 19250)^2 = power t 38500 := by rw [sq,power_mul]
  rw [e]
  have a := power_gain big (by decide : 282500 < 284998)
    (by norm_num : (32768:ℝ) ≤ 600001)
  refine le_trans ?_ a
  rw [show power t 282500 = power t 244000 * power t 0 * power t 38500 by
    rw [power_mul,power_mul]]
  exact le_of_eq (by ring)

end Sketch
end BGT.Gap.Power.Rotations
