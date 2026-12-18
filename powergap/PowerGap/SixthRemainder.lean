/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FifthRemainder

/-! Isolate orders one through five before bounding the geometric tail. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

def sixTailCost (β : ℝ) (k : ℕ) := if 6 ≤ k then β^k else 0

theorem six_tail_total (n : ℕ) {β : ℝ} (p : 0 ≤ β) (s : (n : ℝ)*β ≤ 1/2) :
    ∑ k ∈ range (n+1), n.choose k • sixTailCost β k ≤ 2*((n:ℝ)*β)^6 := by
  match n with
  | 0 => simp [sixTailCost]
  | 1 => simp [sixTailCost,sum_range_succ]; positivity
  | 2 => simp [sixTailCost,sum_range_succ]; positivity
  | 3 => simp [sixTailCost,sum_range_succ]; positivity
  | 4 => simp [sixTailCost,sum_range_succ]; positivity
  | m+5 =>
    let n := m+5
    have q (k : ℕ) (_ : k ∈ range m) :
        n.choose (k+1+1+1+1+1+1) • sixTailCost β (k+1+1+1+1+1+1) ≤ ((n:ℝ)*β)^6*((n:ℝ)*β)^k := by
      rw [nsmul_eq_mul,sixTailCost,ite_eq_left (by omega),
        ← pow_add,show 6+k = k+1+1+1+1+1+1 by omega,mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow _ _) (by positivity)
    have a := sum_le_sum q
    rw [← mul_sum] at a
    have b := a.trans (mul_le_mul_of_nonneg_left (partial_bound m (by positivity) s) (by positivity))
    rw [sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ']
    simp only [show sixTailCost β 0 = 0 by simp [sixTailCost],
      show sixTailCost β (0+1+1+1+1+1) = 0 by simp [sixTailCost],
      show sixTailCost β (0+1) = 0 by simp [sixTailCost],
      show sixTailCost β (0+1+1+1+1) = 0 by simp [sixTailCost],
      show sixTailCost β (0+1+1+1) = 0 by simp [sixTailCost],
      show sixTailCost β (0+1+1) = 0 by simp [sixTailCost],smul_zero,add_zero]
    exact b.trans_eq (mul_comm _ _)

variable {I : Type} [Fintype I] [DecidableEq I]

theorem six_order_sum (f : Finset I → ℝ) {β : ℝ}
    (p : 0 ≤ β) (fit : (Fintype.card I:ℝ)*β ≤ 1/2)
    (high : ∀ s, 6 ≤ s.card → f s ≤ β^s.card) :
    ∑ s ∈ (univ : Finset I).powerset.erase ∅, f s ≤
      (∑ i : I, f {i}) + (∑ s ∈ (univ : Finset I).powersetCard 2, f s) +
      (∑ s ∈ (univ : Finset I).powersetCard 3, f s) +
      (∑ s ∈ (univ : Finset I).powersetCard 4, f s) +
      (∑ s ∈ (univ : Finset I).powersetCard 5, f s) +
        2*((Fintype.card I:ℝ)*β)^6 := by
  let g := fun s : Finset I => (if s.card = 1 then f s else 0) +
    (if s.card = 2 then f s else 0) + (if s.card = 3 then f s else 0) +
    (if s.card = 4 then f s else 0) + (if s.card = 5 then f s else 0) + sixTailCost β s.card
  have a (s : Finset I) (h : s ∈ univ.powerset.erase ∅) : f s ≤ g s := by
    have k := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp h).1)
    by_cases t : 6 ≤ s.card
    · simpa [g,sixTailCost,t,show s.card ≠ 1 by omega,show s.card ≠ 2 by omega,show s.card ≠ 3 by omega,
      show s.card ≠ 4 by omega,show s.card ≠ 5 by omega] using high s t
    rcases (show s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 ∨ s.card = 5 by omega) with e | e | e | e | e <;> simp [g,sixTailCost,e]
  refine (sum_le_sum a).trans ?_
  rw [sum_erase_eq_sub (by simp),show g ∅ = 0 by simp [g,sixTailCost],sub_zero]
  unfold g
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,order_part,order_part,order_part,order_part,order_part,powersetCard_one,sum_map,
    sum_powerset_apply_card (sixTailCost β),card_univ]
  exact add_le_add le_rfl (six_tail_total _ p fit)

end Sketch
end BGT.Gap.Power.Rotations
