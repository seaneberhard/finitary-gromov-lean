/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Point
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Counting all tests on the support window in terms of the original
volume. The exponent in the inverse potential measures the trace budget. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Test
open Finset Filter Real
open scoped Pointwise

variable {x a c u n : ℝ} {k m w : ℕ}

set_option exponentiation.threshold 25000000

theorem charge (big : 64 ≤ x) (dim : c ≤ x^k) (vol : u ≤ x^k)
    (count : 0 ≤ n) (nc : n ≤ 2*x) (small : (k:ℝ) ≤ x) :
    2*c + 2*(u*n) + u*((k:ℝ)*(x^4)^(k+1)) ≤ x^(8*(k+1)) := by
  have p : 0 < x := by linarith
  have o : 1 ≤ x := by linarith
  let H := x^(k+1)
  have hp : 0 < H := by unfold H; positivity
  have h : 64 ≤ H := big.trans (le_self_pow₀ o (Nat.succ_ne_zero k))
  have h₁ : c ≤ H := dim.trans (pow_le_pow_right₀ o (Nat.le_succ k))
  have h₂ : u*n ≤ 2*H := (mul_le_mul vol nc count (pow_nonneg p.le _)).trans_eq (by
    unfold H; rw [pow_succ]; ring)
  have h₃ : u*((k:ℝ)*(x^4)^(k+1)) ≤ H*H^4 := by
    rw [← mul_assoc,← pow_mul,mul_comm 4,pow_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (mul_le_mul vol small (by positivity) (by positivity)).trans_eq (pow_succ _ _).symm
  have h₄ : 6*H ≤ H*H^4 := by
    have q : 6 ≤ H^4 := (by linarith : 6 ≤ H).trans
      (le_self_pow₀ (by linarith) (by decide : 4 ≠ 0))
    rw [mul_comm 6]
    exact mul_le_mul_of_nonneg_left q hp.le
  have h₅ : 2*H^5 ≤ H^8 := by
    have q : 2 ≤ H^3 := (by linarith : 2 ≤ H).trans
      (le_self_pow₀ (by linarith) (by decide : 3 ≠ 0))
    exact (mul_le_mul_of_nonneg_right q (by positivity)).trans_eq (pow_add _ 3 5).symm
  rw [mul_comm 8,pow_mul]
  change _ ≤ H^8
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem charge_exp {L : ℕ} (e : L = 2^m) (cost : 8*(k+1)*m ≤ L)
    (big : 64 ≤ L) : (L:ℝ)^(8*(k+1)) < exp L := by
  have lp : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  rw [← exp_log (pow_pos lp (8*(k+1))),log_pow]
  apply exp_lt_exp.mpr
  have b : log (L:ℝ) < m := by
    have p : 0 < m := by
      by_contra! z
      have := Nat.eq_zero_of_le_zero z
      simp [this] at e
      omega
    rw [e,Nat.cast_pow,Nat.cast_ofNat,log_pow]
    have q : log 2 < 1 := by
      have h := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num)
      linarith
    exact mul_lt_of_lt_one_right (by positivity) q
  apply (mul_lt_mul_of_pos_left b (by positivity : 0 < ((8*(k+1):ℕ):ℝ))).trans_le
  exact_mod_cast cost

theorem charge_low (big : 64 ≤ x) :
    x^(8*(k+1)) < ((2*(x^500)⁻¹)^(k+1))⁻¹ := by
  have p : 0 < x := by linarith
  have o : 1 ≤ x := by linarith
  rw [pow_mul,← inv_pow]
  apply pow_lt_pow_left₀ _ (by positivity) (Nat.succ_ne_zero _)
  field_simp
  exact (by linarith : 2 < x).trans_le (le_self_pow₀ o (by decide : 492 ≠ 0))

theorem size_fit (big : 64 ≤ x) : 2 + (3*x)^2 ≤ x^4 ∧ x^4*(x^500)⁻¹ ≤ 1 := by
  have p : 0 < x := by linarith
  have o : 1 ≤ x := by linarith
  constructor
  · have h : 11 ≤ x^2 := (by linarith : 11 ≤ x).trans (le_self_pow₀ o (by decide : 2 ≠ 0))
    linarith only [h,mul_le_mul_of_nonneg_right h (sq_nonneg x)]
  rw [← div_eq_mul_inv,div_le_one (by positivity)]
  exact pow_le_pow_right₀ o (by decide)

theorem signal_cost (big : 64 ≤ x) :
    2*(4*x*x)*(2*(x^8)^512)*(4*x*(x^5000)⁻¹) ≤ ((x^8)^18)⁻¹ * (x^500)⁻¹ := by
  have p : 0 < x := by linarith
  have o : 1 ≤ x := by linarith
  field_simp
  norm_num
  exact big.trans (le_self_pow₀ o (by decide : 257 ≠ 0))

end BGT.Gap.Power.Test
