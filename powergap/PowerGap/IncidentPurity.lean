/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PairCovariance
public import PowerGap.PaintPurity

/-! Control the second purity sum using the covariance identity for pairs and the norm bounds at common positions. -/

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

set_option maxHeartbeats 1400000 in
theorem purity_two_incident (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ θ)
    (extra : 0 ≤ δ) (small : (Fintype.card I:ℝ)^5*θ^4 ≤ δ^5)
    (fit : ((Fintype.card I:ℝ)^2)^5*((finrank ℝ E:ℝ)*‖mat (raw v)‖^5) ≤ δ^5) :
    ∑ s ∈ (univ : Finset I).powersetCard 2, purity (splitSet s D) v ≤
      10^20*(10^20*1+100*δ)+100*δ := by
  let S := (univ : Finset I).powersetCard 2
  rw [sum_subtype S (p := fun s => s ∈ S) (fun _ => Iff.rfl)]
  simp_rw [block_purity (split_cooperates _)]
  have c : (Fintype.card (SlotPair I):ℝ) ≤ (Fintype.card I:ℝ)^2 := by
    exact_mod_cast (slot_pair_count (I := I))
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) c 5)
    (show 0 ≤ (finrank ℝ E:ℝ)*‖mat (raw v)‖^5 by positivity)
  have q := block_family (fun s : SlotPair I => s.val) norm
  refine (tested_sum (fun s : SlotPair I => block v s.val) _ (rows_small norm)).trans
    (paint_sum (I := SlotPair I) (J := I) (S := fun i : SlotPair I => i.val) (h := 2)
      (A := fun s : SlotPair I => block v s.val) (b := 10^20*1+100*δ)
      (δ := (finrank ℝ E:ℝ)*‖mat (raw v)‖^5) q (by positivity) (by positivity) extra
      (h.trans fit) (fun i => (mem_powersetCard.mp i.property).2) le_rfl
      ?_ ?_)
  · intro x a e
    refine incident_variance q x a e (by positivity) (by linarith only [extra]) ?_
    intro i
    have z := common_bound i b norm (cap i) extra small x
    rw [incident_eq,sum_apply,sum_inner] at z
    exact z
  exact fun a z r p q => five_cap (s := a.val) (t := z.val) (r := r.val)
    (p := p.val) (q := q.val) b v

end Sketch
end BGT.Gap.Power.Rotations
