/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TwinVariance

/-! Sum the projected variance with its geometric tail at order 336. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical


def fittedTail (β : ℝ) (k : ℕ) := if 336 ≤ k then β^k else 0

theorem fitted_tail_total (n : ℕ) {β : ℝ} (p : 0 ≤ β) (s : (n : ℝ)*β ≤ 1/2) :
    ∑ k ∈ range (n+1), n.choose k • fittedTail β k ≤ 2*((n:ℝ)*β)^336 := by
  have z (w : ℕ) (u : w ≤ 336) : ∑ k ∈ range w, n.choose k • fittedTail β k = 0 := by
    refine sum_eq_zero fun k hk => ?_
    have l := (mem_range.mp hk).trans_le u
    rw [fittedTail,ite_eq_right (not_le_of_gt l),smul_zero]
  by_cases h : n+1 ≤ 336
  · rw [z _ h]
    positivity
  let m := n+1-336
  have q (k : ℕ) (_ : k ∈ range m) :
      n.choose (336+k) • fittedTail β (336+k) ≤ ((n:ℝ)*β)^336*((n:ℝ)*β)^k := by
    rw [nsmul_eq_mul,fittedTail,ite_eq_left (by omega),← pow_add,mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow _ _) (by positivity)
  have a := sum_le_sum q
  rw [← mul_sum] at a
  have b := a.trans (mul_le_mul_of_nonneg_left (partial_bound m (by positivity) s) (by positivity))
  rw [show n+1=336+m by unfold m;omega,sum_range_add,z _ le_rfl,zero_add,mul_comm (2:ℝ)]
  exact b

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem fitted_order_sum (f : Finset I → ℝ) {β w : ℝ}
    (p : 0 ≤ β) (q : 0 ≤ w) (fit : (Fintype.card I:ℝ)*β ≤ 1/2)
    (small : ∀ s, s.card ≤ 335 → f s ≤ β^s.card*w)
    (large : ∀ s, 336 ≤ s.card → f s ≤ β^s.card) :
    ∑ s ∈ (univ : Finset I).powerset.erase ∅, f s ≤
      2*((Fintype.card I:ℝ)*β)*w + 2*((Fintype.card I:ℝ)*β)^336 := by
  let g := fun s : Finset I => nonzeroTerm β s.card*w + fittedTail β s.card
  have a (s : Finset I) (h : s ∈ univ.powerset.erase ∅) : f s ≤ g s := by
    have k := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp h).1)
    unfold g
    rw [nonzeroTerm,ite_eq_left (show 1 ≤ s.card from k),fittedTail]
    split
    next t => exact (large s t).trans (le_add_of_nonneg_left (by positivity))
    next t => rw [add_zero]; exact small s (by omega)
  refine (sum_le_sum a).trans ?_
  rw [sum_erase_eq_sub (by simp),show g ∅ = 0 by simp [g,nonzeroTerm,fittedTail],sub_zero]
  unfold g
  rw [sum_add_distrib,← sum_mul,sum_powerset_apply_card (nonzeroTerm β),
    sum_powerset_apply_card (fittedTail β),card_univ]
  exact add_le_add (mul_le_mul_of_nonneg_right (nonzero_sum _ p fit) q) (fitted_tail_total _ p fit)

theorem fitted_variance (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    {v : (I → D) → E} {w : ℝ} (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (q : 0 ≤ w) (small : ∀ s : Finset I, s.card ≤ 335 → purity (splitSet s D) v ≤ w)
    (fit : (Fintype.card I : ℝ)*(2 / Fintype.card M) ≤ 1/2) :
    (univ.expect fun u : I → Table M D => ‖sampled u v - raw v‖^2) ≤
      2*((Fintype.card I:ℝ)*(2 / Fintype.card M))*w +
      2*((Fintype.card I:ℝ)*(2 / Fintype.card M))^336 := by
  simp only [sampled,raw_mix]
  rw [mix_variance _ _ _ (mean_weight M)]
  simp_rw [weight_cov]
  rw [quad_sum _ (fun s => piece M s)]
  refine fitted_order_sum _ (by positivity) q fit ?_ ?_
  · intro s h
    exact (second_piece M v s).trans (mul_le_mul_of_nonneg_left (small s h) (by positivity))
  intro s _
  refine (second_piece M v s).trans (mul_le_of_le_one_right (by positivity) ?_)
  exact (purity_le _ v).trans ((pow_le_pow_left₀
    (sum_nonneg fun _ _ => sq_nonneg _) norm 2).trans_eq (one_pow 2))

end Sketch
end BGT.Gap.Power.Rotations
