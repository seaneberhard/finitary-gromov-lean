/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioParameters

/-! The dimension is at most 2.01 times the logarithmic budget divided by the logarithmic radius of the dyadic approximation. This leaves room for the restart. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

variable {R m k e L j r : ℕ} {H α : ℝ}
set_option exponentiation.threshold 25000000

namespace Parameters
variable (h : Parameters R m k e L j H)
include h

theorem high_e : 100 ≤ e := by have := h.far; have := h.init; omega
theorem me : m ≤ e := by have := h.far; omega
theorem poly : 1000000*e^8 ≤ L := by rw [h.radix]; exact polynomial h.high_e
theorem big : 100 ≤ L := by
  have u := h.high_e
  have := h.poly
  have := Nat.le_self_pow (by decide : 8 ≠ 0) e
  omega

theorem lp : 0 < L := Nat.zero_lt_of_lt h.big
theorem cast : 100 ≤ (L:ℝ) := by exact_mod_cast h.big
theorem logp : 0 < log L := Real.log_pos (by linarith only [h.cast])
theorem logeq : log L = e*log 2 := by rw [h.radix,log_power]
theorem logle : log L ≤ e := by
  rw [h.logeq]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) two_high

theorem enough : 10^16*log L ≤ H := by
  linarith only [h.low,h.lower]

theorem hp : 0 < H := lt_of_lt_of_le (mul_pos (by norm_num) h.logp) h.enough

theorem jp : 0 < j := by
  have t := h.trace
  by_contra! bad
  rw [show j = 0 by omega,Nat.cast_zero,zero_mul] at t
  exact h.hp.not_ge t

theorem dimension : ((2*j+4:ℕ):ℝ) * log L ≤ (201/100)*H/1000000000 := by
  push_cast
  linarith only [h.rank,h.enough,h.logp]

theorem cap : H ≤ (k:ℝ)*log L := by
  have l : (m:ℝ) ≤ e := by exact_mod_cast h.me
  rw [h.logeq]
  have z := h.upper
  rw [Nat.cast_mul] at z
  exact z.le.trans (by rw [mul_comm (m:ℝ),mul_assoc]; gcongr)

theorem dk : 2*j+4 ≤ k := by
  have z : ((2*j+4:ℕ):ℝ) ≤ k := le_of_mul_le_mul_right
    (h.dimension.trans (by linarith only [h.hp,h.cap])) h.logp
  exact_mod_cast z

theorem dense : ((e*4003*(2*j+4):ℕ):ℝ)*log 2 ≤ 8050/1000000000*H := by
  have c := h.dimension
  rw [h.logeq] at c
  push_cast at c ⊢
  linarith only [h.hp,c]

theorem aux : 2*j+4 ≤ e^2 := h.dk.trans (h.small.trans (Nat.pow_le_pow_left h.me _))

theorem dsmall : 2*j+4 ≤ L := by
  have u := Nat.pow_le_pow_right (by have := h.high_e; omega : 0 < e) (by decide : 2 ≤ 8)
  have := h.poly
  have := h.aux
  omega

theorem words : m*k ≤ e^3 := by
  rw [pow_succ']
  exact Nat.mul_le_mul h.me (h.small.trans (Nat.pow_le_pow_left h.me 2))

theorem hsmall : H ≤ ((e^3:ℕ):ℝ) :=
  h.upper.le.trans ((mul_le_of_le_one_right (Nat.cast_nonneg _) two_high).trans
    (Nat.cast_le.mpr h.words))

end Parameters

end BGT.Gap.Power.Ratio
