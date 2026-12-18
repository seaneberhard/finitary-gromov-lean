/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SlotTriples
public import PowerGap.LowOrders

/-! All triples together contribute at most four times the square of the order. -/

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

theorem purity_three_total (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1) (extra : 0 ≤ δ)
    (fit : (Fintype.card I:ℝ)^6*((finrank ℝ E:ℝ)*‖mat (raw v)‖^2) ≤ δ^2) :
    ∑ s ∈ (univ : Finset I).powersetCard 3, purity (splitSet s D) v ≤
      3*(Fintype.card I:ℝ)^2+δ := by
  let S := (univ : Finset I).powersetCard 3
  rw [sum_subtype S (p := fun s => s ∈ S) (fun _ => Iff.rfl)]
  simp_rw [block_purity (split_cooperates _)]
  have c : (Fintype.card (SlotTriple I):ℝ) ≤ (Fintype.card I:ℝ)^3 := by
    exact_mod_cast (slot_triple_count (I := I))
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) c 2)
    (show 0 ≤ (finrank ℝ E:ℝ)*‖mat (raw v)‖^2 by positivity)
  rw [← pow_mul] at h
  have q := overlap_sum_bound (block_family (fun s : SlotTriple I => s.val) norm)
    triple_meets triple_meets_count triple_meets_sym (by positivity) extra (h.trans fit)
    (fun _ _ a => pair_cap b v (triple_far_disjoint a))
  push_cast at q
  exact (tested_sum (fun s : SlotTriple I => block v s.val) _ (rows_small norm)).trans q

theorem purity_three_estimate (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1) (dp : 0 < (finrank ℝ E:ℝ))
    (flat : (finrank ℝ E:ℝ)*‖mat (raw v)‖ ≤ 10)
    (fit : 100*(Fintype.card I:ℝ)^2 ≤ finrank ℝ E) :
    ∑ s ∈ (univ : Finset I).powersetCard 3, purity (splitSet s D) v ≤
      4*(Fintype.card I:ℝ)^2 := by
  have h := mul_le_mul_of_nonneg_left
    (square_room dp (norm_nonneg _) flat fit) (sq_nonneg (Fintype.card I:ℝ))
  rw [← mul_assoc,← pow_add,← sq] at h
  refine (purity_three_total b norm (sq_nonneg _) h).trans ?_
  linarith

end Sketch
end BGT.Gap.Power.Rotations
