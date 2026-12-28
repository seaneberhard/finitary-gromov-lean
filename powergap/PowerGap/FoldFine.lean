/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldBill

/-! The requested long product precision suffices for every local record. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
namespace ShortProbes
open Sketch

variable {n d h i m B t j k H J : ℕ}
set_option exponentiation.threshold 25000000

theorem clock_fine (big : 6000001 ≤ t) (nn : 6000001 ≤ n) (hi : n ≤ 2^t)
    (dim : d ≤ n) (steps : 2*(separationIndex H+1) ≤ t) (jp : 1 ≤ J) :
    √(d:ℝ)*(2*((2:ℝ)^(t^16*J))⁻¹) < invPower n (100*t^10) ^ penalty H J := by
  let y := 100*t^10*penalty H J
  have s : (2:ℕ)^(t+1)*n^y < 2^(t^16*J) := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi y)) ?_
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (price_precision big steps jp)
  have h : √(d:ℝ) ≤ (2:ℝ)^t := by
    refine le_trans (b := (n:ℝ)) ?_ (by exact_mod_cast hi)
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,(Nat.cast_le.mpr dim).trans
      (le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))⟩
  have p : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [invPower_pow,invPower,power,Nat.cast_pow,← mul_assoc,← div_eq_mul_inv,← one_div,
    div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ (2:ℝ)^t*2*(n:ℝ)^y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by norm_num)) (by positivity)
    _ < _ := by rw [← pow_succ]; exact_mod_cast s

end ShortProbes
end BGT.Gap.Power.Rotations
