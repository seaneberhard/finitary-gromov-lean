/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BiasLoss

/-! Use the same energy ratio to set the covariance threshold and the target mean-square error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 3600000
variable {t : ℕ} {a b d z w y : ℝ}

def energyRatio (t : ℕ) (a : ℝ) := a/invPower t 1244

theorem ratio_one (big : 600001 ≤ t) (h : invPower t 1244 < a) :
    1 ≤ energyRatio t a := (one_le_div (invPower_pos big _)).mpr h.le

theorem ratio_energy (big : 600001 ≤ t) (a : ℝ) :
    energyRatio t a*invPower t 1244 = a := div_mul_cancel₀ _ (invPower_pos big _).ne'

theorem ratio_margin (big : 600001 ≤ t) (p : 0 < d) (dim : d ≤ power t 300000)
    (h : invPower t 1244 < a) :
    energyRatio t a*invPower t 301245 ≤ a/d-2*(tower t 4)⁻¹ := by
  have u := ratio_one big h
  have v : (tower t 4)⁻¹ ≤ energyRatio t a*invPower t 301245 :=
    ((inv_le_inv₀ (tower_pos _ _) (power_pos big _)).mpr
      (polynomial_le_tower big (by decide) _ (by decide))).trans
        (le_mul_of_one_le_left (invPower_pos big _).le u)
  have l : energyRatio t a*invPower t 301244 ≤ a/d := by
    rw [← invPower_mul t 1244 300000,← mul_assoc,ratio_energy big,invPower,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left ((invPower_pos big _).trans h).le p dim
  have m := mul_le_mul_of_nonneg_left (invPower_gain big (by decide : 301244 < 301245)
    (by norm_num : (3:ℝ) ≤ 600001)) (zero_le_one.trans u)
  linarith only [l,v,m]

theorem scaled_variance (big : 600001 ≤ t) (h : invPower t 1244 < a)
    (v : z ≤ invPower t 2485*a) :
    3*(invPower t 299389)^2+(invPower t 299389/2)*z ≤
      energyRatio t a^2*invPower t 303113 := by
  have p := invPower_pos big 299389
  have u := ratio_one big h
  have e : z ≤ energyRatio t a^2*invPower t 3729 := by
    refine v.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_self_pow₀ u (by decide : (2:ℕ) ≠ 0)) (invPower_pos big 3729).le))
    rw [← invPower_mul t 1244 2485,← mul_assoc,ratio_energy big,mul_comm]
  have f := mul_le_mul_of_nonneg_left e p.le
  rw [mul_left_comm,invPower_mul] at f
  have m := (invPower_mono big (by decide : 299389+3729 ≤ 299389*2)).trans
    (le_mul_of_one_le_left (invPower_pos big _).le (one_le_pow₀ u (n := 2)))
  have w := mul_le_mul_of_nonneg_left (invPower_gain big (by decide : 303113 < 299389+3729)
    (by norm_num : (4:ℝ) ≤ 600001)) (sq_nonneg (energyRatio t a))
  rw [sq (invPower t 299389),invPower_mul]
  linarith only [m,f,w,mul_nonneg (sq_nonneg (energyRatio t a)) (invPower_pos big (299389+3729)).le]

theorem ratio_rank (big : 600001 ≤ t) (y : ℝ) :
    y^2*invPower t 303112 ≤ power t 299388*(y*invPower t 301246)^2 := by
  rw [mul_pow,mul_left_comm (power t _)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [sq (invPower t 301246),invPower_mul,invPower,invPower,← one_div,← div_eq_mul_inv,
    div_le_div_iff₀ (power_pos big _) (power_pos big _),one_mul,power_mul]
  exact power_mono big (by decide)

theorem ratio_perturbation (big : 600001 ≤ t) (hy : 1 ≤ y) (p : 0 ≤ w)
    (l : y*invPower t 301245*w ≤ b+y*invPower t 301246*w) :
    invPower t 301246*w ≤ b := by
  have u := mul_le_mul_of_nonneg_left (invPower_gain big (by decide : 301245 < 301246)
    (by norm_num : (2:ℝ) ≤ 600001)) (zero_le_one.trans hy)
  have v := le_mul_of_one_le_left (invPower_pos big 301246).le hy
  linarith only [l,mul_le_mul_of_nonneg_right u p,mul_le_mul_of_nonneg_right v p]

end Sketch
end BGT.Gap.Power.Rotations
