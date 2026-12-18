/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SlotQuadruples
public import PowerGap.TriplePurity

/-! Bound the fourth order contribution to the variance before using the geometric remainder. -/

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

theorem purity_four_total (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1) (extra : 0 ≤ δ)
    (fit : (Fintype.card I:ℝ)^8*((finrank ℝ E:ℝ)*‖mat (raw v)‖^2) ≤ δ^2) :
    ∑ s ∈ (univ : Finset I).powersetCard 4, purity (splitSet s D) v ≤
      4*(Fintype.card I:ℝ)^3+δ := by
  let S := (univ : Finset I).powersetCard 4
  rw [sum_subtype S (p := fun s => s ∈ S) (fun _ => Iff.rfl)]
  simp_rw [block_purity (split_cooperates _)]
  have c : (Fintype.card (SlotQuadruple I):ℝ) ≤ (Fintype.card I:ℝ)^4 := by
    exact_mod_cast (slot_quadruple_count (I := I))
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) c 2)
    (show 0 ≤ (finrank ℝ E:ℝ)*‖mat (raw v)‖^2 by positivity)
  rw [← pow_mul] at h
  have q := overlap_sum_bound (block_family (fun s : SlotQuadruple I => s.val) norm)
    quadruple_meets quadruple_meets_count quadruple_meets_sym (by positivity) extra (h.trans fit)
    (fun _ _ a => pair_cap b v (quadruple_far_disjoint a))
  push_cast at q
  exact (tested_sum (fun s : SlotQuadruple I => block v s.val) _ (rows_small norm)).trans q

theorem purity_four_estimate (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1) (dp : 0 < (finrank ℝ E:ℝ))
    (flat : (finrank ℝ E:ℝ)*‖mat (raw v)‖ ≤ 10)
    (fit : 100*(Fintype.card I:ℝ)^2 ≤ finrank ℝ E) :
    ∑ s ∈ (univ : Finset I).powersetCard 4, purity (splitSet s D) v ≤
      5*(Fintype.card I:ℝ)^3 := by
  have h := mul_le_mul_of_nonneg_left
    (square_room dp (norm_nonneg _) flat fit) (show 0 ≤ (Fintype.card I:ℝ)^4 by positivity)
  rw [← mul_assoc,← pow_add,show (Fintype.card I:ℝ)^4*(Fintype.card I:ℝ)^2 = ((Fintype.card I:ℝ)^3)^2 by ring] at h
  refine (purity_four_total b norm (by positivity) h).trans ?_
  linarith

end Sketch
end BGT.Gap.Power.Rotations
