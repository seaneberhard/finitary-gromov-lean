/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MaxPower

/-! The interval of tested powers shrinks as the selected trace increases. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {t B v M r : ℕ} {x : ℝ}

theorem score_lower (big : 6000001 ≤ t) (ht : t^(2*B+3) ≤ M)
    (start : ((t:ℝ)^B)⁻¹ ≤ x) :
    (t:ℝ)^3 ≤ (M:ℝ)*x^2 := by
  have p : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
  have h : (t:ℝ)^(2*B+3) ≤ M := by exact_mod_cast ht
  refine le_trans ?_ (mul_le_mul h (pow_le_pow_left₀ (by positivity) start 2)
    (sq_nonneg _) (by positivity))
  rw [pow_add,mul_comm 2 B,pow_mul,inv_pow]
  field_simp
  exact le_rfl

theorem score_room (big : 6000001 ≤ t) (vp : 0 < v)
    (pos : 0 ≤ x) (hi : x ≤ ((t:ℝ)^(v-1))⁻¹)
    (h : (t:ℝ)^3 ≤ r*x^2) : 2*t^(2*v) < r := by
  have tp : (2:ℝ) < t := by exact_mod_cast (by omega : 2 < t)
  have h' := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos hi 2)
    (by positivity))
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)] at h'
  have d : 3+(v-1)*2 = 1+2*v := by omega
  rw [← pow_mul,← pow_add,d,pow_add,pow_one] at h'
  have l := (mul_lt_mul_of_pos_right tp (by positivity : (0:ℝ) < (t:ℝ)^(2*v))).trans_le h'
  exact_mod_cast l

theorem weighted_cost (big : 6000001 ≤ t) (vp : 0 < v)
    (pos : 0 ≤ x) (hi : x ≤ ((t:ℝ)^(v-1))⁻¹) :
    ((t^(2*v):ℕ):ℝ)*((t:ℝ)^313*x^2) ≤ (t:ℝ)^315 := by
  have tp : (1:ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  rw [Nat.cast_pow]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ pos hi 2) (by positivity)) (by positivity)) ?_
  rw [inv_pow,← pow_mul,← mul_assoc,← pow_add,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    ← pow_add]
  exact pow_le_pow_right₀ tp (by omega)

theorem score_floor (mp : 0 < M) (rm : r ≤ M)
    (pos : 0 ≤ x) (h : (M:ℝ)*(((t:ℝ)^B)⁻¹)^2 ≤ r*x^2) :
    ((t:ℝ)^B)⁻¹ ≤ x := by
  have a := le_of_mul_le_mul_left
    (h.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast rm : (r:ℝ) ≤ M) (sq_nonneg _))) (by positivity)
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) pos a

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
