/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioRadius
public import PowerGap.RatioTraceCost
public import PowerGap.RatioDepth

/-! Numerical bounds for the short averaging walk, the finite window and the nearly harmonic displacement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

variable {R m k e L j r : ℕ} {H α : ℝ}
set_option exponentiation.threshold 25000000

namespace Parameters
variable (h : Parameters R m k e L j H)
include h

theorem wave_large : 2 ≤ L^999999993 := by
  refine le_trans (by have := h.big; omega : 2 ≤ L) ?_
  apply Nat.le_self_pow; omega

theorem wave_start : 8*((L^999999993:ℕ):ℝ)^2*L ≤ ((L^999999995:ℕ):ℝ)^2 := by
  push_cast
  rw [← pow_mul,← pow_mul,mul_assoc,← pow_succ]
  have a : 8 ≤ (L:ℝ)^3 := by
    linarith only [h.cast,le_self_pow₀ h.one (by decide : 3 ≠ 0)]
  refine (mul_le_mul_of_nonneg_right a (by positivity)).trans ?_
  rw [← pow_add]

theorem wave_time : m*k*L^999999995+1+L^999999993+1 ≤ L^999999997 := by
  have b : m*k*L^999999995 ≤ L^999999996 := by
    rw [pow_succ' L 999999995]
    exact Nat.mul_le_mul_right _ (by have := h.init_size; omega)
  have a : L^999999993 ≤ L^999999996 := by
    apply Nat.pow_le_pow_right h.lp; omega
  have c : 4*L^999999996 ≤ L^999999997 := by
    rw [pow_succ' L 999999996]
    exact Nat.mul_le_mul_right _ (by have := h.big; omega)
  have := h.wave_large
  omega

theorem wave_cost :
    2*((2*L^999999997+1:ℕ):ℝ) * L ≤ ((L^999999993:ℕ):ℝ)^2*((L:ℝ)^999999980)⁻¹ := by
  have p := h.posL
  push_cast
  have u := one_le_pow₀ h.one (n := 999999997)
  have b : 6 ≤ (L:ℝ)^8 := by
    linarith only [h.cast,le_self_pow₀ h.one (by decide : 8 ≠ 0)]
  calc
    _ ≤ 6*(L:ℝ)^999999997*L :=
      mul_le_mul_of_nonneg_right (by linarith only [u]) p.le
    _ ≤ (L:ℝ)^8 * (L:ℝ)^999999997 * L := by gcongr
    _ = _ := by
      rw [← pow_add,← pow_succ,← pow_mul,← div_eq_mul_inv,eq_div_iff (by positivity),← pow_add]

theorem trace_room : 2*((L^200)^8)^512+2 ≤ L^999999997 := by
  rw [← pow_mul,← pow_mul]
  have b : 4*L^(200*(8*512)) ≤ L^999999997 := by
    refine le_trans ?_ (show L^(200*(8*512)+1) ≤ L^999999997 by
      apply Nat.pow_le_pow_right h.lp; omega)
    rw [pow_succ' L (200*(8*512))]
    exact Nat.mul_le_mul_right _ (by have := h.big; omega)
  have p := h.lp
  have a : 0 < L^(200*(8*512)) := by positivity
  omega

end Parameters

end BGT.Gap.Power.Ratio
