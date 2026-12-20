/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TierSchedule

/-! Two separate harmonic charges for the empty and nonempty remainders. -/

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

theorem empty_cost (big : 600001 ≤ t) {r : ℝ} (pr : 0 ≤ r)
    (slots : r+j ≤ 8*power t a) (rank : r ≤ 4*power t a)
    (dim : power t k ≤ (d:ℝ)) (fit : a+a+(a+a)+530 < m+k+(k+k)) :
    (2/power t m)*(r+j)^2*(d:ℝ)⁻¹*(10*r*(d:ℝ)⁻¹)^2 ≤ (power t 530)⁻¹ := by
  have p := (power_pos big _).trans_le dim
  have f := power_pos big m
  have g := power_pos big 530
  have w := coeff big (by norm_num : (204800:ℝ) ≤ 600001) fit
  simp only [← power_mul] at w
  have x := mul_le_mul_of_nonneg_right (mul_le_mul
    (pow_le_pow_left₀ (by positivity) slots 2)
    (pow_le_pow_left₀ pr rank 2) (by positivity) (by positivity)) g.le
  have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (power_pos big k).le dim 3) f.le
  field_simp
  linarith only [w,x,z]

theorem nonempty_cost (big : 600001 ≤ t) {r : ℝ} (pr : 0 ≤ r)
    (slots : r+j ≤ 8*power t a) (dim : power t k ≤ (d:ℝ))
    (fit : a+a+530+2 ≤ m+k+45000) :
    (2/power t m)*(r+j)^2*(d:ℝ)⁻¹*(51001*(power t 45000)⁻¹) ≤ (power t 530)⁻¹ := by
  have p := (power_pos big _).trans_le dim
  have f := power_pos big m
  have g := power_pos big 530
  have h := power_pos big 45000
  have w := power_gain_two big fit (by norm_num : (6528128:ℝ) ≤ 600001^2)
  simp only [← power_mul] at w
  have x := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) slots 2) g.le
  have z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dim f.le) h.le
  field_simp
  linarith only [w,x,z]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
