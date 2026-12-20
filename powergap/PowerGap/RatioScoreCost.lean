/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioTraceCost

/-! Time, drift and translation costs for the marked quadratic probe. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

variable {R m k e L j r : ℕ} {H α : ℝ}
set_option exponentiation.threshold 25000000

namespace Parameters
variable (h : Parameters R m k e L j H)
include h

theorem score_size : 2+(6*((L:ℝ)+1))^2 ≤ (L:ℝ)^4 := by
  have a : 6*((L:ℝ)+1) ≤ 7*L := by linarith only [h.cast]
  have b : 100 ≤ (L:ℝ)^2 := by nlinarith only [h.cast]
  linarith only [pow_le_pow_left₀ (by positivity) a 2,
    mul_le_mul_of_nonneg_right b (sq_nonneg (L:ℝ)),b]

theorem fit : (L:ℝ)^4*((L:ℝ)^998900000)⁻¹ ≤ 1 := by
  have p := h.posL
  rw [← div_eq_mul_inv,div_le_one (by positivity)]
  apply pow_le_pow_right₀ h.one; omega

theorem drift : ((L:ℝ)^999999980)⁻¹ ≤ L := by
  refine le_trans ?_ h.one
  exact inv_le_one_of_one_le₀ (one_le_pow₀ h.one)

theorem score_time :
    8*(2*(16*((L:ℝ)+1)*((L^200:ℕ):ℝ))*
      ((2*((L^200)^8)^512+1:ℕ):ℝ)*(8*((L:ℝ)+1)*((L:ℝ)^999999980)⁻¹)) ≤
      (((((L^200)^8)^18:ℕ):ℝ))⁻¹*((L:ℝ)^998900000)⁻¹ := by
  have p := h.posL
  push_cast
  have a : 8 ≤ (L:ℝ)^1 := by rw [pow_one]; linarith only [h.cast]
  have b : 2 ≤ (L:ℝ)^1 := by linarith only [a]
  have c : 16 ≤ (L:ℝ)^1 := by rw [pow_one]; linarith only [h.cast]
  have d : (L:ℝ)+1 ≤ (L:ℝ)^2 := by nlinarith only [h.cast]
  have w : 2*(((L:ℝ)^200)^8)^512+1 ≤ (L:ℝ)^819201 := by
    rw [← pow_mul,← pow_mul]
    change 2*(L:ℝ)^819200+1 ≤ _
    have u := one_le_pow₀ h.one (n := 819200)
    rw [pow_succ' (L:ℝ) 819200]
    nlinarith only [u,h.cast]
  calc
    _ ≤ (L:ℝ)^1 * ((L:ℝ)^1*((L:ℝ)^1*(L:ℝ)^2*(L:ℝ)^200)*(L:ℝ)^819201*
        ((L:ℝ)^1*(L:ℝ)^2*((L:ℝ)^999999980)⁻¹)) := by gcongr
    _ ≤ _ := by
      rw [← mul_assoc _ _ (((L:ℝ)^999999980)⁻¹),← mul_assoc _ _ (((L:ℝ)^999999980)⁻¹)]
      simp only [← pow_add,← pow_mul,← mul_inv]
      rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
      apply pow_le_pow_right₀ h.one; norm_num

end Parameters

end BGT.Gap.Power.Ratio
