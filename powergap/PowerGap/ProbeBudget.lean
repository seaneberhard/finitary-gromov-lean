/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SkewEstimate
public import PowerGap.RadiusVariation

/-! Room in the skew-probe estimates. The auxiliary scaling tests a skew matrix with operator norm at most t to the power minus 137000. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t a b i j k l : ℕ} {x y c d : ℝ}

theorem power_pow (t i j : ℕ) : (power t i)^j = power t (i*j) := by
  simp only [power,← Nat.cast_pow,pow_mul]

theorem invPower_pow (t i j : ℕ) : (invPower t i)^j = invPower t (i*j) := by
  rw [invPower,invPower,inv_pow,power_pow]

theorem power_inv_bound (big : 6000001 ≤ t) (le : i+k ≤ j) :
    power t i*invPower t j ≤ invPower t k := by
  rw [invPower,invPower,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (power_pos big _) (power_pos big _),one_mul,power_mul]
  exact power_mono big le

theorem power_inv_gain (big : 6000001 ≤ t) (le : i+k < j) (b : c ≤ 6000001) :
    c*power t i*invPower t j ≤ invPower t k := by
  rw [invPower,invPower,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (power_pos big _) (power_pos big _),one_mul,mul_assoc,power_mul]
  exact power_gain big le b

theorem invPower_one (big : 6000001 ≤ t) (i : ℕ) : invPower t i ≤ 1 :=
  (inv_le_one₀ (power_pos big i)).mpr (power_one big _)

theorem skew_scale (big : 6000001 ≤ t) (p : 0 ≤ x) (u : x ≤ invPower t 137000) :
    (power t 60000*x)^2 ≤ invPower t 154000 := by
  have n := power_pos big 60000
  refine (pow_le_pow_left₀ (mul_nonneg n.le p)
    ((mul_le_mul_of_nonneg_left u n.le).trans
      (power_inv_bound big (by decide : 60000+77000 ≤ 137000))) 2).trans ?_
  rw [invPower_pow]

theorem skew_room (big : 6000001 ≤ t) (dim : d ≤ power t 300000)
    (test : (power t 60000)^2*x ≤ 1280+18*(invPower t 154000)^2*d) :
    x ≤ invPower t 119999 := by
  have m : (invPower t 154000)^2*d ≤ 1 := by
    rw [mul_comm,invPower_pow]
    have u := mul_le_mul_of_nonneg_right dim (invPower_pos big (154000*2)).le
    exact u.trans ((power_inv_bound big (by decide : 300000+0 ≤ 154000*2)).trans
      (invPower_one big _))
  rw [power_pow,mul_comm (power _ _)] at test
  have a : x*power t (60000*2) ≤ 1298 := by linarith only [m,test]
  exact ((le_div_iff₀ (power_pos big _)).mpr a).trans
    ((div_eq_mul_inv _ _).le.trans (invPower_gain big (by decide) (by norm_num)))

theorem clip_room (big : 6000001 ≤ t) (p : 0 ≤ d) (dim : d ≤ power t 300000) :
    d*(d+2)/temp t^2 ≤ invPower t 119999 := by
  have z : d+2 ≤ power t 300001 := by
    linarith only [dim,power_one big 300000,power_gain big
      (by decide : 300000 < 300001) (by norm_num : (3:ℝ) ≤ 6000001)]
  rw [temp,power_pow,div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul dim z (by positivity) (power_pos big _).le)
    (invPower_pos big _).le).trans ?_
  rw [power_mul]
  exact power_inv_bound big (by decide)

end Sketch
end BGT.Gap.Power.Rotations
