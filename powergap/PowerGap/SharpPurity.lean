/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MeetingPairs
public import PowerGap.NeighborBound

/-! Summing two-slot purities using the one-slot norm bound. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D U A B C E : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype U] [Fintype A] [Fintype B] [Fintype C]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s t : Finset I} {v : (I → D) → E} {θ δ : ℝ}

theorem purity_two_sharp (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ θ)
    {w : ℝ} (tp : 0 ≤ θ) (p : 0 ≤ w) (u : θ ≤ w^2) (extra : 0 ≤ δ)
    (fit : (Fintype.card I:ℝ)^4*((finrank ℝ E:ℝ)*‖mat (raw v)‖^2) ≤ δ^2) :
    ∑ s ∈ (univ : Finset I).powersetCard 2, purity (splitSet s D) v ≤
      1+w*(2*(Fintype.card I:ℝ))+δ := by
  let S := (univ : Finset I).powersetCard 2
  rw [sum_subtype S (p := fun s => s ∈ S) (fun _ => Iff.rfl)]
  simp_rw [block_purity (split_cooperates _)]
  have c : (Fintype.card (SlotPair I):ℝ) ≤ (Fintype.card I:ℝ)^2 := by
    exact_mod_cast (slot_pair_count (I := I))
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) c 2)
    (show 0 ≤ (finrank ℝ E:ℝ)*‖mat (raw v)‖^2 by positivity)
  rw [← pow_mul] at h
  have q := neighbor_bound (block_family (fun s : SlotPair I => s.val) norm)
    meets meets_count meets_sym (by positivity) extra (h.trans fit) p
    (meet_cap b norm cap tp p u)
    (fun _ _ a => pair_cap b v (far_disjoint a))
  push_cast at q
  exact (tested_sum (fun s : SlotPair I => block v s.val) _ (rows_small norm)).trans q

end Sketch
end BGT.Gap.Power.Rotations
