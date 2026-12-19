/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SeventhLists

/-! Use a uniform estimate through order six, then bound the remaining variance by a geometric series. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

def nonzeroTerm (β : ℝ) (k : ℕ) : ℝ := if 1 ≤ k then β^k else 0

theorem nonzero_sum (n : ℕ) {β : ℝ} (p : 0 ≤ β) (fit : (n : ℝ)*β ≤ 1/2) :
    ∑ k ∈ range (n+1), n.choose k • nonzeroTerm β k ≤ 2*((n:ℝ)*β) := by
  have q (k : ℕ) (_ : k ∈ range n) :
      n.choose (k+1) • nonzeroTerm β (k+1) ≤ ((n:ℝ)*β)*((n:ℝ)*β)^k := by
    rw [nsmul_eq_mul,nonzeroTerm,ite_eq_left (by omega),← pow_succ',mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow _ _) (by positivity)
  have a := sum_le_sum q
  rw [← mul_sum] at a
  have b := a.trans (mul_le_mul_of_nonneg_left (partial_bound n (by positivity) fit) (by positivity))
  rw [sum_range_succ',show nonzeroTerm β 0 = 0 by simp [nonzeroTerm],smul_zero,add_zero]
  exact b.trans_eq (mul_comm _ _)

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem twin_order_sum (f : Finset I → ℝ) {β w : ℝ}
    (p : 0 ≤ β) (q : 0 ≤ w) (fit : (Fintype.card I:ℝ)*β ≤ 1/2)
    (small : ∀ s, s.card ≤ 6 → f s ≤ β^s.card*w)
    (large : ∀ s, 7 ≤ s.card → f s ≤ β^s.card) :
    ∑ s ∈ (univ : Finset I).powerset.erase ∅, f s ≤
      2*((Fintype.card I:ℝ)*β)*w + 2*((Fintype.card I:ℝ)*β)^7 := by
  let g := fun s : Finset I => nonzeroTerm β s.card*w + sevenTailCost β s.card
  have a (s : Finset I) (h : s ∈ univ.powerset.erase ∅) : f s ≤ g s := by
    have k := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp h).1)
    unfold g
    rw [nonzeroTerm,ite_eq_left (show 1 ≤ s.card from k),sevenTailCost]
    split
    next t => exact (large s t).trans (le_add_of_nonneg_left (by positivity))
    next t => rw [add_zero]; exact small s (by omega)
  refine (sum_le_sum a).trans ?_
  rw [sum_erase_eq_sub (by simp),show g ∅ = 0 by simp [g,nonzeroTerm,sevenTailCost],sub_zero]
  unfold g
  rw [sum_add_distrib,← sum_mul,sum_powerset_apply_card (nonzeroTerm β),
    sum_powerset_apply_card (sevenTailCost β),card_univ]
  exact add_le_add (mul_le_mul_of_nonneg_right (nonzero_sum _ p fit) q) (seven_tail_total _ p fit)

theorem twin_variance (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    {v : (I → D) → E} {w : ℝ} (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (q : 0 ≤ w) (small : ∀ s : Finset I, s.card ≤ 6 → purity (splitSet s D) v ≤ w)
    (fit : (Fintype.card I : ℝ)*(2 / Fintype.card M) ≤ 1/2) :
    (univ.expect fun u : I → Table M D => ‖sampled u v - raw v‖^2) ≤
      2*((Fintype.card I:ℝ)*(2 / Fintype.card M))*w +
      2*((Fintype.card I:ℝ)*(2 / Fintype.card M))^7 := by
  simp only [sampled,raw_mix]
  rw [mix_variance _ _ _ (mean_weight M)]
  simp_rw [weight_cov]
  rw [quad_sum _ (fun s => piece M s)]
  refine twin_order_sum _ (by positivity) q fit ?_ ?_
  · intro s h
    exact (second_piece M v s).trans (mul_le_mul_of_nonneg_left (small s h) (by positivity))
  intro s _
  refine (second_piece M v s).trans (mul_le_of_le_one_right (by positivity) ?_)
  exact (purity_le _ v).trans ((pow_le_pow_left₀
    (sum_nonneg fun _ _ => sq_nonneg _) norm 2).trans_eq (one_pow 2))

end Sketch
end BGT.Gap.Power.Rotations
