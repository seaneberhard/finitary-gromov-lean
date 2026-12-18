/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BlockProducts
public import PowerGap.SlotPairs
public import PowerGap.TripleSum
public import PowerGap.OverlapSum

/-! Bound the total purity at each of the first two orders using the common distinguished slot. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

variable {s t r : Finset I} {v : (I → D) → E} {e : (I → D) ≃ U × V}

omit [FiniteDimensional ℝ E] in
theorem tested_sum (A : X → E →L[ℝ] E) (x : E) (n : ‖x‖ ≤ 1) :
    ∑ i, ⟪A i x,x⟫ ≤ ‖∑ i, A i‖ := by
  rw [← sum_inner,← sum_apply,real_inner_comm]
  exact bounded_test _ x n

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem rows_small (norm : ∑ x, ‖v x‖^2 ≤ 1) :
    ‖(WithLp.toLp 2 v : Rows (I → D) E)‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [PiLp.norm_sq_eq_of_L2,one_pow]
  exact norm

theorem purity_one_total (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ θ)
    (tt : 0 ≤ θ) (extra : 0 ≤ δ)
    (fit : (Fintype.card I:ℝ)^3*((finrank ℝ E:ℝ)*‖mat (raw v)‖^3) ≤ δ^3) :
    ∑ i, purity (splitAt i D) v ≤ 3*θ+δ := by
  simp_rw [block_purity (single_cooperates _)]
  refine (tested_sum (fun i => block v {i}) _ (rows_small norm)).trans
    (triple_sum_bound (one_family b cap) tt (by positivity) extra fit ?_)
  exact fun _ _ _ a d c => triple_cap b v (disjoint_singleton.mpr a)
    (disjoint_singleton.mpr d) (disjoint_singleton.mpr c)

theorem purity_two_total (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1) (extra : 0 ≤ δ)
    (fit : (Fintype.card I:ℝ)^4*((finrank ℝ E:ℝ)*‖mat (raw v)‖^2) ≤ δ^2) :
    ∑ s ∈ (univ : Finset I).powersetCard 2, purity (splitSet s D) v ≤
      2*(Fintype.card I:ℝ)+δ := by
  let S := (univ : Finset I).powersetCard 2
  rw [sum_subtype S (p := fun s => s ∈ S) (fun _ => Iff.rfl)]
  simp_rw [block_purity (split_cooperates _)]
  have c : (Fintype.card (SlotPair I):ℝ) ≤ (Fintype.card I:ℝ)^2 := by
    exact_mod_cast (slot_pair_count (I := I))
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) c 2)
    (show 0 ≤ (finrank ℝ E:ℝ)*‖mat (raw v)‖^2 by positivity)
  rw [← pow_mul] at h
  have q := overlap_sum_bound (block_family (fun s : SlotPair I => s.val) norm)
    meets meets_count meets_sym (by positivity) extra (h.trans fit)
    (fun _ _ a => pair_cap b v (far_disjoint a))
  push_cast at q
  exact (tested_sum (fun s : SlotPair I => block v s.val) _ (rows_small norm)).trans q

end Sketch
end BGT.Gap.Power.Rotations
