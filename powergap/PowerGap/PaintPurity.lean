/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PaintSum
public import PowerGap.FiveCap
public import PowerGap.QuarticPurity
public import PowerGap.SharpPurity

/-! Control the first two sums of purities by the same five-color estimate. -/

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

theorem fifth_room {j d n c : ℝ} (jp : 0 ≤ j) (q : 0 < d) (r : 0 ≤ n)
    (flat : d*n ≤ 10) (fit : 100000*j^5 ≤ d^4*c^5) :
    j^5*(d*n^5) ≤ c^5 := by
  apply le_of_mul_le_mul_left _ (pow_pos q 4)
  calc
    d^4*(j^5*(d*n^5)) = (d*n)^5*j^5 := by ring
    _ ≤ 10^5*j^5 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) flat 5) (by positivity)
    _ ≤ _ := by norm_num; exact fit

theorem purity_one_fifth (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ θ)
    (tt : 0 ≤ θ) (extra : 0 ≤ δ)
    (fit : (Fintype.card I:ℝ)^5*((finrank ℝ E:ℝ)*‖mat (raw v)‖^5) ≤ δ^5) :
    ∑ i, purity (splitAt i D) v ≤ 10^20*θ+100*δ := by
  simp_rw [block_purity (single_cooperates _)]
  refine (tested_sum (fun i => block v {i}) _ (rows_small norm)).trans
    (paint_sum (S := fun i => {i}) (one_family b cap) tt (by positivity) extra fit
      (fun i => card_singleton i) (by decide)
      (fun _ a e => paint_single (one_family b cap) a e) ?_)
  exact fun _ _ _ _ _ => five_cap b v

set_option maxHeartbeats 1400000 in
theorem purity_two_fifth (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ θ)
    {w : ℝ} (tp : 0 ≤ θ) (p : 0 ≤ w) (u : θ ≤ w^2) (extra : 0 ≤ δ)
    (fit : ((Fintype.card I:ℝ)^2)^5*((finrank ℝ E:ℝ)*‖mat (raw v)‖^5) ≤ δ^5) :
    ∑ s ∈ (univ : Finset I).powersetCard 2, purity (splitSet s D) v ≤
      10^20*(1+w*(2*(Fintype.card I:ℝ)))+100*δ := by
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
      (A := fun s : SlotPair I => block v s.val) (b := 1+w*(2*(Fintype.card I:ℝ)))
      (δ := (finrank ℝ E:ℝ)*‖mat (raw v)‖^5) q (by positivity) (by positivity) extra
      (h.trans fit) (fun i => (mem_powersetCard.mp i.property).2) le_rfl
      (fun _ a e => paint_pairs (J := I) (B := fun s : SlotPair I => block v s.val) q a e p (meet_cap b norm cap tp p u)) ?_)
  exact fun a z r p q => five_cap (s := a.val) (t := z.val) (r := r.val)
    (p := p.val) (q := q.val) b v

end Sketch
end BGT.Gap.Power.Rotations
