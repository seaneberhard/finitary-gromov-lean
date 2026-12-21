/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScoreRoom

/-! Clip the trace at the scalar threshold before maximizing the weighted fourth power. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {t I B : ℕ} {x : ℝ}

def clipSquare (t I : ℕ) (x : ℝ) := (t:ℝ)^I * min x ((t:ℝ)^I)⁻¹ ^ 2

theorem clip_le (tp : 0 < (t:ℝ)) (p : 0 ≤ x) :
    0 ≤ clipSquare t I x ∧ clipSquare t I x ≤ x := by
  let z := min x ((t:ℝ)^I)⁻¹
  have z0 : 0 ≤ z := le_min p (by positivity)
  have h : z ≤ ((t:ℝ)^I)⁻¹ := min_le_right _ _
  unfold clipSquare
  refine ⟨by positivity,?_⟩
  change (t:ℝ)^I * z^2 ≤ x
  calc
    _ ≤ (t:ℝ)^I * (z * ((t:ℝ)^I)⁻¹) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h z0) (by positivity)
    _ = z := by field_simp
    _ ≤ _ := min_le_left _ _

theorem clip_start (tp : 1 ≤ (t:ℝ)) (le : I ≤ B)
    (start : ((t:ℝ)^B)⁻¹ ≤ x) :
    ((t:ℝ)^(2*B-I))⁻¹ ≤ clipSquare t I x := by
  have p : 0 < (t:ℝ) := zero_lt_one.trans_le tp
  have l := le_min start (inv_anti₀ (pow_pos p I) (pow_le_pow_right₀ tp le))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) l 2) (pow_pos p I).le)
  rw [inv_pow,← pow_mul,mul_comm B,← div_eq_mul_inv,le_div_iff₀ (by positivity),
    show (t:ℝ)^(2*B) = (t:ℝ)^((2*B-I)+I) by congr 1; omega,pow_add,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

theorem clip_floor (tp : 0 < (t:ℝ)) (le : I ≤ B) (p : 0 ≤ x)
    (low : ((t:ℝ)^(2*B-I))⁻¹ ≤ clipSquare t I x) :
    ((t:ℝ)^B)⁻¹ ≤ x := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) p
  apply le_of_mul_le_mul_left _ (pow_pos tp I)
  have u : 0 ≤ min x ((t:ℝ)^I)⁻¹ := le_min p (by positivity)
  refine le_trans ?_ (low.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ u (min_le_left _ _) 2) (pow_pos tp I).le))
  rw [inv_pow,← pow_mul,mul_comm B,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    show (t:ℝ)^(2*B) = (t:ℝ)^((2*B-I)+I) by congr 1; omega,pow_add,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

theorem root_tail (big : 6000001 ≤ t) {v : ℕ} (vp : 0 < v)
    (pos : 0 ≤ x) (hi : x ≤ ((t:ℝ)^(v-1))⁻¹) :
    ((t^(2*v):ℕ):ℝ)*((t:ℝ)^993*x^2) ≤ (t:ℝ)^995 := by
  have tp : (1:ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  rw [Nat.cast_pow]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ pos hi 2) (by positivity)) (by positivity)) ?_
  rw [inv_pow,← pow_mul,← mul_assoc,← pow_add,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    ← pow_add]
  exact pow_le_pow_right₀ tp (by omega)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
