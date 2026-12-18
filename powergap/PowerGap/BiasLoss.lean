/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DesignSteps

/-! The deficit from one grows geometrically until the first moment drops below one percent. The last squaring and mixed product retain a polynomial bias. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1200000
variable {t i j k : ℕ} {x y c : ℝ}

abbrev invPower (t i : ℕ) : ℝ := (power t i)⁻¹

theorem invPower_pos (big : 600001 ≤ t) (i : ℕ) : 0 < invPower t i :=
  inv_pos.mpr (power_pos big i)

theorem invPower_gain (big : 600001 ≤ t) (lt : i < j) {c : ℝ} (l : c ≤ 600001) :
    c * invPower t j ≤ invPower t i := by
  rw [invPower,invPower,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (power_pos big _) (power_pos big _),one_mul]
  exact power_gain big lt l

theorem invPower_mono (big : 600001 ≤ t) (lt : i ≤ j) :
    invPower t j ≤ invPower t i :=
  (inv_le_inv₀ (power_pos big _) (power_pos big _)).mpr (power_mono big lt)

theorem invPower_mul (t i j : ℕ) : invPower t i * invPower t j = invPower t (i+j) := by
  rw [invPower,invPower,invPower,← mul_inv,power_mul]

theorem invPower_tiny (big : 600001 ≤ t) (lt : 1 ≤ i) :
    invPower t i ≤ 1/600001 := by
  rw [invPower,one_div]
  exact (inv_le_inv₀ (power_pos big _) (by norm_num)).mpr (power_big big _ lt)

theorem deficit_grows (big : 600001 ≤ t) (h : invPower t 22500 ≤ 1-x) (b : 1/100 ≤ x)
    (e : y ≤ x^2 + 2*invPower t 22550) :
    (1+1/200)*(1-x) ≤ 1-y := by
  have d := invPower_gain big (by decide : 22500 < 22550) (by norm_num : (400:ℝ) ≤ 600001)
  have p := (invPower_pos big _).le.trans h
  linarith only [h,e,d,mul_le_mul_of_nonneg_right b p]

theorem last_bias (big : 600001 ≤ t) (b : 1/100 ≤ x)
    (e : x^2 - 2*invPower t 22550 ≤ y) : invPower t 1000 ≤ y := by
  linarith only [pow_le_pow_left₀ (by norm_num) b 2,e,invPower_tiny big (by decide : 1 ≤ 1000),
    invPower_tiny big (by decide : 1 ≤ 22550)]

theorem keep_bias (big : 600001 ≤ t) (b : invPower t i ≤ x)
    (j₁ : i+i < j) (j₂ : j ≤ 22550) :
    invPower t j ≤ x^2 - 2*invPower t 22550 := by
  have g := invPower_gain big j₁ (by norm_num : (3:ℝ) ≤ 600001)
  rw [← invPower_mul,← sq] at g
  linarith only [g,invPower_mono big j₂,pow_le_pow_left₀ (invPower_pos big _).le b 2]

end Sketch
end BGT.Gap.Power.Rotations
