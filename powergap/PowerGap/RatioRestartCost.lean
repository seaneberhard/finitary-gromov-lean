/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioTraceCost
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The return pays for the coarse net when the target power is at least 51/25. The small surplus is kept explicit. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

variable {R m k e L j r : ℕ} {H α : ℝ}
set_option exponentiation.threshold 25000000

def increase : ℝ := 1+3965/1000000000
def allowance : ℝ := 8050/1000000000

theorem pay_return (high : 51/25 ≤ α) : 1+allowance ≤ increase^α := by
  unfold increase allowance
  refine le_trans ?_ (one_add_mul_self_le_rpow_one_add
    (by norm_num : (-1:ℝ) ≤ 3965/1000000000) (by linarith : 1 ≤ α))
  linarith only [high]

namespace Parameters
variable (h : Parameters R m k e L j H)
include h

theorem long : 4*exp (increase*log R) ≤ ((L^1000003970:ℕ):ℝ) := by
  have p := h.lp
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_exp,Nat.cast_pow,log_pow]
  have a : log 4 ≤ log L := log_le_log (by norm_num) (by linarith only [h.cast])
  unfold increase
  push_cast
  linarith only [a,h.high,h.logp]

theorem return_cost :
    2*((2*L^1000003970+1:ℕ):ℝ)*((L:ℝ)^4000)⁻¹*((L:ℝ)^999999980)⁻¹ < 1 := by
  have p := h.posL
  push_cast
  have a := one_le_pow₀ h.one (n := 1000003970)
  have b : 6 < (L:ℝ)^10 := by
    have l := le_self_pow₀ h.one (by decide : 10 ≠ 0)
    linarith only [l,h.cast]
  rw [mul_assoc,← mul_inv,← pow_add,← div_eq_mul_inv,div_lt_one (by positivity)]
  rw [show 4000+999999980 = 1000003970+10 by decide,pow_add]
  linarith only [a,mul_lt_mul_of_pos_left b (by positivity : 0 < (L:ℝ)^1000003970)]

theorem net (n : ℕ) (k : ℕ) (eq : n = k+2) :
    4*(L:ℝ)+((L:ℝ)^k)⁻¹ ≤ 2^(e*n)*((L:ℝ)^k)⁻¹ := by
  have p := h.posL
  have c : (2:ℝ)^e = L := by exact_mod_cast h.radix.symm
  rw [pow_mul,c,eq,pow_add,mul_comm ((L:ℝ)^k),mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  have b := inv_le_one_of_one_le₀ (one_le_pow₀ h.one (n := k))
  nlinarith only [b,h.cast]

theorem fine :
    4*(L:ℝ)+(((L^200:ℕ):ℝ)^40)⁻¹ ≤ 2^(e*8400)*(((L^200:ℕ):ℝ)^40)⁻¹ := by
  rw [Nat.cast_pow,← pow_mul]
  apply (h.net 8002 (200*40) (by decide)).trans
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left e (by decide))) (by positivity)

theorem tiny :
    ((L:ℝ)^4001)⁻¹ + 2*(((L^200:ℕ):ℝ)^24)⁻¹ ≤ ((L:ℝ)^4000)⁻¹ := by
  have p := h.posL
  rw [Nat.cast_pow,← pow_mul]
  have a : ((L:ℝ)^(200*24))⁻¹ ≤ ((L:ℝ)^4001)⁻¹ := by
    simp only [← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h.one (by decide))
  have b : 3*((L:ℝ)^4001)⁻¹ ≤ ((L:ℝ)^4000)⁻¹ := by field_simp; linarith only [h.cast]
  linarith only [a,b]

theorem tiny_last : (((L^200:ℕ):ℝ)^22)⁻¹ ≤ ((L:ℝ)^4000)⁻¹ := by
  have p := h.posL
  rw [Nat.cast_pow,← pow_mul]
  simp only [← one_div]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h.one (by decide))

end Parameters

end BGT.Gap.Power.Ratio
