/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramLedger

/-! Power gaps paying for pairs, cross terms, partner lists and harmonic traces. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {i : I} {S B : Finset I}
  {β ε u v : ℝ} {H : ℕ} {f g : Finset I → ℝ}

set_option exponentiation.threshold 1200000
variable {t d j k l m a : ℕ}

theorem coeff (big : 600001 ≤ t) {c : ℝ} (h : c ≤ 600001)
    (w : l < m) : c*power t l ≤ power t m := by
  refine (mul_le_mul_of_nonneg_right (h.trans (power_big big 1 le_rfl)) (power_pos big _).le).trans ?_
  rw [power_mul]
  exact power_mono big (by omega)

theorem ceiling_cost (big : 600001 ≤ t) (slots : (j:ℝ) ≤ 2*power t l)
    (fit : l < 14998 + m) :
    (j:ℝ)*(2/power t m) ≤ power t 14998 := by
  rw [← mul_div_assoc,div_le_iff₀ (power_pos big _),power_mul]
  linarith only [slots,coeff big (by norm_num : (4:ℝ) ≤ 600001) fit]

theorem pair_cost (big : 600001 ≤ t) (slots : (j:ℝ) ≤ 2*power t l)
    (fit : 14999+l+530 < m+m) :
    power t 14999*j*(2/power t m)^2 ≤ (power t 530)⁻¹ := by
  rw [div_pow,← mul_div_assoc,← one_div,div_le_div_iff₀ (pow_pos (power_pos big _) _)
    (power_pos big _),one_mul,sq (power t m),power_mul]
  have g := coeff big (by norm_num : (8:ℝ) ≤ 600001) fit
  rw [← power_mul,← power_mul] at g
  have w := mul_le_mul_of_nonneg_left slots (mul_nonneg (power_pos big 14999).le (power_pos big 530).le)
  linarith only [g,w]

theorem cross_cost_list (big : 600001 ≤ t) (slots : (j:ℝ) ≤ 2*power t l)
    (dim : power t k ≤ (d:ℝ)) (fit : 14999+l+530 < m+k) :
    power t 14999*j*(2/power t m)*(d:ℝ)⁻¹ ≤ (power t 530)⁻¹ := by
  have p := (power_pos big _).trans_le dim
  rw [← mul_div_assoc,← div_eq_mul_inv,div_div,← one_div]
  have g := coeff big (by norm_num : (4:ℝ) ≤ 600001) fit
  rw [← power_mul,← power_mul,← power_mul] at g
  have w := mul_le_mul_of_nonneg_left slots (mul_nonneg (power_pos big 14999).le (power_pos big 530).le)
  have z := mul_le_mul_of_nonneg_left dim (power_pos big m).le
  rw [div_le_div_iff₀ (mul_pos (power_pos big _) p) (power_pos big _)]
  linarith only [g,w,z]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
