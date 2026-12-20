/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioPolynomial

/-! The wave, its translated probes and the normal-generation argument all lie inside the original comparison radius. The small quotient can afford a separate loss of length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

variable {R m k e L j r : ℕ} {H α : ℝ}
set_option exponentiation.threshold 25000000

namespace Parameters
variable (h : Parameters R m k e L j H)
include h

theorem within : L^1000000000 ≤ R := by
  have p := h.lp
  have a := h.rad
  apply Nat.cast_le (α := ℝ) |>.mp
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [Nat.cast_pow,log_pow]
  exact_mod_cast h.low

theorem room (short : r ≤ L) : r*(16*L^999999997) ≤ R/2 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  refine le_trans ?_ h.within
  have b : 32*r ≤ L^3 := by
    have p := h.big
    have q := Nat.pow_le_pow_right h.lp (by decide : 2 ≤ 3)
    have a : 32*r ≤ L*L := Nat.mul_le_mul (by omega) short
    rw [← sq] at a
    exact a.trans q
  calc
    _ = (32*r)*L^999999997 := by ring
    _ ≤ L^3*L^999999997 := Nat.mul_le_mul_right _ b
    _ = _ := by rw [← pow_add]

theorem spin_room (short : r ≤ L) : r*((2*L+L^200)*L+L^200) ≤ R := by
  have b := Nat.le_self_pow (by decide : 200 ≠ 0) L
  have c := Nat.le_mul_of_pos_right (L^200) h.lp
  have a : (2*L+L^200)*L+L^200 ≤ 4*(L^200*L) := by
    nlinarith only [c,Nat.mul_le_mul_right L b]
  have t : 4 ≤ L := by have := h.big; omega
  refine (Nat.mul_le_mul short a).trans ?_
  refine (Nat.mul_le_mul_left L (Nat.mul_le_mul_right _ t)).trans ?_
  rw [← pow_succ,← pow_succ',← pow_succ']
  refine le_trans ?_ h.within
  apply Nat.pow_le_pow_right h.lp; omega

theorem comparison : 8*(L:ℝ)^2 ≤ √R := by
  have p : (L:ℝ)^6 ≤ R := by
    have a : L^6 ≤ R := by
      refine le_trans ?_ h.within
      apply Nat.pow_le_pow_right h.lp; omega
    exact_mod_cast a
  apply Real.le_sqrt_of_sq_le
  have a : 64 ≤ (L:ℝ)^2 := by nlinarith only [h.cast]
  calc
    _ = 64*(L:ℝ)^4 := by ring
    _ ≤ (L:ℝ)^2 * (L:ℝ)^4 := mul_le_mul_of_nonneg_right a (by positivity)
    _ = (L:ℝ)^6 := by ring
    _ ≤ _ := p

theorem radius (short : r ≤ L) : ((r*L:ℕ):ℝ) ≤ √R/2 := by
  have u : ((r*L:ℕ):ℝ) ≤ (L:ℝ)^2 := by exact_mod_cast (show r*L ≤ L^2 by
    rw [sq]; exact Nat.mul_le_mul_right _ short)
  linarith only [u,h.comparison,sq_nonneg (L:ℝ)]

theorem volume : H+L*log 2 ≤ √R/4 := by
  nlinarith only [h.hle,h.cast,h.comparison,
    mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) L) two_high]

end Parameters

end BGT.Gap.Power.Ratio
