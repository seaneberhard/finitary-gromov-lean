/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioPolynomial

/-! The weighted reciprocal tests only cost one relative volume, whereas the linear tests can afford its square. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

variable {R m k e L j r : ℕ} {H α : ℝ}
set_option exponentiation.threshold 25000000

namespace Parameters
variable (h : Parameters R m k e L j H)
include h

theorem one : 1 ≤ (L:ℝ) := by linarith only [h.cast]
theorem posL : 0 < (L:ℝ) := by exact_mod_cast h.lp

theorem trace_price :
    log (62+(j:ℝ)*((L:ℝ)^4)^(j+1)) ≤ 6*((j+1:ℕ):ℝ)*log L := by
  have jl : (j:ℝ) ≤ L := by exact_mod_cast (by have := h.dsmall; omega : j ≤ L)
  have lp := h.posL
  have a : 62+(j:ℝ) ≤ (L:ℝ)^2 := by nlinarith only [jl,h.cast]
  have t := one_le_pow₀ (one_le_pow₀ h.one (n := 4)) (n := j+1)
  have b : 62+(j:ℝ)*((L:ℝ)^4)^(j+1) ≤ (L:ℝ)^2*((L:ℝ)^4)^(j+1) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ ((L:ℝ)^4)^(j+1)))
    linarith only [t]
  refine (log_le_log (by positivity) b).trans ?_
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
  push_cast
  linarith only [h.logp,mul_nonneg (Nat.cast_nonneg (α := ℝ) j) h.logp.le]

theorem test_high :
    (exp H)^2*(62+(j:ℝ)*((L:ℝ)^4)^(j+1)) ≤ exp L := by
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_exp,Nat.cast_ofNat]
  exact (add_le_add_right h.trace_price _).trans h.linear_cost

theorem test_low :
    2*exp H*(62+(j:ℝ)*((L:ℝ)^4)^(j+1)) <
      ((2*((L:ℝ)^998900000)⁻¹)^(j+1))⁻¹ := by
  have p := h.posL
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_exp,log_inv,log_pow,log_mul (by positivity) (by positivity),log_inv,log_pow]
  have b := h.trace_price
  have a : log 2 ≤ log L := log_le_log (by norm_num) (by linarith only [h.cast])
  push_cast at b ⊢
  linarith only [h.trace,h.logp,a,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) j),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) j) h.logp.le,b]

end Parameters

end BGT.Gap.Power.Ratio
