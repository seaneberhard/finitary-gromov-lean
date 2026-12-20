/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioCharge

/-! A single elementary comparison absorbs the cost of thickening, the fine net and the exponential linear test. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

variable {R m k e L j r : ℕ} {H α : ℝ}
set_option exponentiation.threshold 25000000

namespace Parameters
variable (h : Parameters R m k e L j H)
include h

theorem epos : 0 < e := Nat.zero_lt_of_lt h.high_e

theorem num (i : ℕ) (le : i ≤ 8) : e^i ≤ e^8 := Nat.pow_le_pow_right h.epos le

theorem init_size : 2*(m*k)+1 ≤ L := by
  have := h.words.trans (h.num 3 (by decide))
  have := Nat.le_self_pow (by decide : 8 ≠ 0) e
  have := h.poly
  have := h.high_e
  omega

theorem thick (s : r ≤ 2*(m*k)) : (r:ℝ)^2*128 ≤ L := by
  have a : r^2 ≤ 4*e^8 := by
    have c := Nat.pow_le_pow_left (s.trans (Nat.mul_le_mul_left 2 h.words)) 2
    rw [mul_pow,← pow_mul] at c
    exact c.trans (Nat.mul_le_mul_left 4 (h.num _ (by decide)))
  exact_mod_cast (show r^2*128 ≤ L by have := h.poly; omega)

theorem fine_size : m*k + (e*8400*(2*j+4) + e*8400*(2*j+4)^2) ≤ L := by
  have a : e*8400*(2*j+4) ≤ 8400*e^8 := by
    refine (Nat.mul_le_mul_left _ h.aux).trans ?_
    rw [mul_comm e, mul_assoc,← pow_succ']
    exact Nat.mul_le_mul_left _ (h.num _ (by decide))
  have b : e*8400*(2*j+4)^2 ≤ 8400*e^8 := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.aux 2)).trans ?_
    rw [mul_comm e,mul_assoc,← pow_mul,← pow_succ']
    exact Nat.mul_le_mul_left _ (h.num _ (by decide))
  have := h.words.trans (h.num 3 (by decide))
  have := h.poly
  omega

theorem hj : j+1 ≤ e^2 := by have := h.aux; omega

theorem linear_cost : 2*H+6*((j+1:ℕ):ℝ)*log L ≤ L := by
  have cap := Nat.mul_le_mul_right e h.hj
  rw [← pow_succ] at cap
  have b : ((j+1:ℕ):ℝ)*log L ≤ ((e^3:ℕ):ℝ) :=
    (mul_le_mul_of_nonneg_left h.logle (Nat.cast_nonneg _)).trans (by exact_mod_cast cap)
  have u : 8*((e^3:ℕ):ℝ) ≤ L := by
    exact_mod_cast (show 8*e^3 ≤ L by have := h.num 3 (by decide); have := h.poly; omega)
  linarith only [h.hsmall,b,u]

theorem hle : H ≤ L := h.hsmall.trans (Nat.cast_le.mpr (by
  have := h.num 3 (by decide); have := h.poly; omega))

theorem jb : 64 ≤ 2^m :=
  Nat.pow_le_pow_right (n := 2) (by decide) (by have := h.init; omega : 6 ≤ m)

theorem jl : 2^m ≤ L := by
  rw [h.radix]
  exact Nat.pow_le_pow_right (by decide) h.me

theorem inner : 2*(2^m)^5021*2^m+2*(2^m)^5021*2^m ≤ L := by
  rw [h.radix,← two_mul,← mul_assoc,← mul_assoc]
  change 2^2*(2^m)^5021*2^m ≤ _
  rw [← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := h.far; have := h.init; omega)

end Parameters

end BGT.Gap.Power.Ratio
