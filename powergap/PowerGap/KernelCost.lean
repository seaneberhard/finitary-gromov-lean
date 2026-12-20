/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.KernelRows

/-! The squared exterior inner product can cost exponentially many labels in the dimension. This is small compared with the available packing. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {t d r : ℕ}
set_option exponentiation.threshold 25000000

def rowLoss (d : ℕ) : ℕ := 2^(4*d)

theorem rowLoss_pos (d : ℕ) : 0 < rowLoss d := by unfold rowLoss; positivity

theorem row_afford (big : 6000001 ≤ t) (large : t^1899996 ≤ d)
    (cost : r ≤ 2^(2*d)) :
    2*(rowLoss d:ℝ)⁻¹*r ≤ invPower t 371000 := by
  have p : 0 < t := by omega
  have a : t^4 ≤ d := (Nat.pow_le_pow_right p (by decide)).trans large
  have z : t^371000 ≤ (2:ℕ)^(t^4) := by
    have h := polynomial_le_tower big (by decide : 371000 ≤ 10000000) 4 (by decide)
    unfold power tower at h
    exact_mod_cast h
  have c : 2*r*t^371000 ≤ rowLoss d := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ cost) z).trans ?_
    rw [← pow_succ',← pow_add]
    have q : 1 ≤ t^4 := one_le_pow₀ p
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [mul_right_comm,← div_eq_mul_inv,invPower,← one_div,
    div_le_div_iff₀ (Nat.cast_pos.mpr (rowLoss_pos _)) (power_pos big _),one_mul]
  unfold power
  exact_mod_cast c

theorem row_small (big : 6000001 ≤ t) (large : t^1899996 ≤ d) :
    (rowLoss d:ℝ)⁻¹ ≤ invPower t 371000 := by
  have h := row_afford big large (one_le_pow₀ (by decide : (1:ℕ) ≤ 2) : 1 ≤ 2^(2*d))
  rw [Nat.cast_one,mul_one] at h
  linarith only [h,inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (rowLoss d))]

theorem row_detect (big : 6000001 ≤ t) (dp : 0 < d) :
    invPower t 1^d < (rowLoss d:ℝ)⁻¹ := by
  rw [invPower,inv_pow]
  apply (inv_lt_inv₀ (pow_pos (power_pos big _) _) (Nat.cast_pos.mpr (rowLoss_pos _))).mpr
  have e : rowLoss d < (t^1)^d := by
    rw [rowLoss,pow_mul,pow_one]
    exact Nat.pow_lt_pow_left (by omega) dp.ne'
  unfold power
  exact_mod_cast e

end Sketch
end BGT.Gap.Power.Rotations
