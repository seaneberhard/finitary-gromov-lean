/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CircleSums

/-! Normalized geometric sums are bounded and Lipschitz. Products preserve the bounds with an additive loss in the Lipschitz constant. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {x y : ℂ} {L : ℕ} {C : Type}

def axis (L : ℕ) (x : ℂ) := (L:ℂ)⁻¹ * ∑ i ∈ range L, x^i

theorem axis_one (lp : 0 < L) : axis L 1 = 1 := by
  simp [axis,ne_of_gt lp]

theorem axis_bound (lp : 0 < L) (a : ‖x‖ = 1) : ‖axis L x‖ ≤ 1 := by
  rw [axis,norm_mul,norm_inv,Complex.norm_natCast,
    inv_mul_le_iff₀ (show 0 < (L:ℝ) by positivity)]
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow,a]

theorem axis_small (lp : 0 < L) (a : ‖x‖ = 1) (d : 4 ≤ (L:ℝ)*‖x-1‖) :
    ‖axis L x‖ ≤ 1/2 := by
  have p : 0 < ‖x-1‖ := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) d)
    (by positivity)
  rw [axis,norm_mul,norm_inv,Complex.norm_natCast,
    inv_mul_le_iff₀ (show 0 < (L:ℝ) by positivity)]
  apply le_of_mul_le_mul_right _ p
  linarith only [sum_bound a L,d]

theorem axis_lip (lp : 0 < L) (a : ‖x‖ = 1) (b : ‖y‖ = 1) :
    ‖axis L x - axis L y‖ ≤ L*‖x-y‖ := by
  rw [axis,axis,← mul_sub,norm_mul,norm_inv,Complex.norm_natCast,
    inv_mul_le_iff₀ (show 0 < (L:ℝ) by positivity),← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have e (i : ℕ) (h : i ∈ range L) : ‖x^i-y^i‖ ≤ L*‖x-y‖ :=
    (powers_lip a.le b.le i).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (mem_range.mp h).le) (norm_nonneg _))
  exact (sum_le_sum e).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])

theorem product_bound (f : C → ℂ) (a : ∀ i, ‖f i‖ ≤ 1) (s : Finset C) :
    ‖∏ i ∈ s, f i‖ ≤ 1 := by
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => a i)

theorem product_lip (f g : C → ℂ) (a : ∀ i, ‖f i‖ ≤ 1) (b : ∀ i, ‖g i‖ ≤ 1)
    {d : ℝ} (h : ∀ i, ‖f i-g i‖ ≤ d) (s : Finset C) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ s.card*d := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f i * ∏ j ∈ s, g j) _).trans
      (add_le_add ?_ ?_)
    · rw [← mul_sub,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (a i)).trans ih
    rw [← sub_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (product_bound _ b _)).trans (h i)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
