/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramSchedule

/-! The cost of testing up to a variable order. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {β : ℝ}
set_option exponentiation.threshold 1200000
variable {t d j k l m a u : ℕ}

theorem tier_ceiling (big : 600001 ≤ t) (slots : (j:ℝ) ≤ 2*power t l)
    (fit : l < (u-1) + m) :
    (j:ℝ)*(2/power t m) ≤ power t (u-1) := by
  rw [← mul_div_assoc,div_le_iff₀ (power_pos big _),power_mul]
  linarith only [slots,coeff big (by norm_num : (4:ℝ) ≤ 600001) fit]

theorem tier_pair (big : 600001 ≤ t) (slots : (j:ℝ) ≤ 2*power t l)
    (fit : u+l+27000 < m+m) :
    power t u*j*(2/power t m)^2 ≤ (power t 27000)⁻¹ := by
  rw [div_pow,← mul_div_assoc,← one_div,div_le_div_iff₀ (pow_pos (power_pos big _) _)
    (power_pos big _),one_mul,sq (power t m),power_mul]
  have g := coeff big (by norm_num : (8:ℝ) ≤ 600001) fit
  rw [← power_mul,← power_mul] at g
  have w := mul_le_mul_of_nonneg_left slots (mul_nonneg (power_pos big u).le (power_pos big 27000).le)
  linarith only [g,w]

theorem tier_cross (big : 600001 ≤ t) (slots : (j:ℝ) ≤ 2*power t l)
    (dim : power t k ≤ (d:ℝ)) (fit : u+l+27000 < m+k) :
    power t u*j*(2/power t m)*(d:ℝ)⁻¹ ≤ (power t 27000)⁻¹ := by
  have p := (power_pos big _).trans_le dim
  rw [← mul_div_assoc,← div_eq_mul_inv,div_div,← one_div]
  have g := coeff big (by norm_num : (4:ℝ) ≤ 600001) fit
  rw [← power_mul,← power_mul,← power_mul] at g
  have w := mul_le_mul_of_nonneg_left slots (mul_nonneg (power_pos big u).le (power_pos big 27000).le)
  have z := mul_le_mul_of_nonneg_left dim (power_pos big m).le
  rw [div_le_div_iff₀ (mul_pos (power_pos big _) p) (power_pos big _)]
  linarith only [g,w,z]

theorem tier_harmonic (big : 600001 ≤ t) {r : ℝ} (pr : 0 ≤ r)
    (slots : r+j ≤ 8*power t a) (dim : power t k ≤ (d:ℝ)) (fit : a+a+27000 < m+k) :
    (2/power t m)*(r+j)^2*(d:ℝ)⁻¹ ≤ (power t 27000)⁻¹ := by
  have p := (power_pos big _).trans_le dim
  rw [div_mul_eq_mul_div,← div_eq_mul_inv,div_div,← one_div,
    div_le_div_iff₀ (mul_pos (power_pos big _) p) (power_pos big _)]
  have g := coeff big (by norm_num : (128:ℝ) ≤ 600001) fit
  rw [← power_mul,← power_mul,← power_mul] at g
  have w := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) slots 2) (power_pos big 27000).le
  have z := mul_le_mul_of_nonneg_left dim (power_pos big m).le
  linarith only [g,w,z]


end CutGram

end Sketch
end BGT.Gap.Power.Rotations
