/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CommonTwo
public import PowerGap.SparseCovariance
public import PowerGap.PaintPurity
public import PowerGap.TripleIntersections

/-! Use the five-color bound with the one-slot cap at orders three and four. -/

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

set_option maxHeartbeats 1300000 in
theorem sparse_purity (m : ℕ) (low : m+2 ≤ 4) (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ θ)
    {w : ℝ} (tp : 0 ≤ θ) (p : 0 ≤ w) (u : θ ≤ w^2) (extra : 0 ≤ δ)
    (fit : ((Fintype.card I:ℝ)^(m+2))^5*((finrank ℝ E:ℝ)*‖mat (raw v)‖^5) ≤ δ^5) :
    ∑ s ∈ (univ : Finset I).powersetCard (m+2), purity (splitSet s D) v ≤
      10^34*((↑((m+2).choose 2*Fintype.card I^m):ℝ)+w*↑((m+2)*Fintype.card I^(m+1)))+
        10000*δ := by
  let S := (univ : Finset I).powersetCard (m+2)
  rw [sum_subtype S (p := fun s => s ∈ S) (fun _ => Iff.rfl)]
  simp_rw [block_purity (split_cooperates _)]
  have c : (Fintype.card (CutSet I (m+1)):ℝ) ≤ (Fintype.card I:ℝ)^(m+2) := by
    exact_mod_cast (slot_degree_count (I := I) (m := m+1))
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) c 5)
    (show 0 ≤ (finrank ℝ E:ℝ)*‖mat (raw v)‖^5 by positivity)
  have q := block_family (fun s : CutSet I (m+1) => s.val) norm
  refine (tested_sum (fun s : CutSet I (m+1) => block v s.val) _ (rows_small norm)).trans
    (sparse_sum (I := CutSet I (m+1)) (J := I) (S := fun i : CutSet I (m+1) => i.val)
      (h := m+2) (A := fun s : CutSet I (m+1) => block v s.val)
      (b := (↑((m+2).choose 2*Fintype.card I^m):ℝ)+w*↑((m+2)*Fintype.card I^(m+1)))
      (δ := (finrank ℝ E:ℝ)*‖mat (raw v)‖^5) q (by positivity) (by positivity) extra
      (h.trans fit) (fun i => (mem_powersetCard.mp i.property).2) low ?_ ?_)
  · intro x a e
    refine sparse_cov (S := fun i : CutSet I (m+1) => i.val) q
      degree_meets common_two degree_meets_count degree_meets_sym
      common_two_count common_two_sym p a e ?_ (fun _ _ h => degree_far_disjoint h)
    intro i k h n
    obtain ⟨y,r⟩ := common_one h n
    refine crossed_blocks p ?_ x
    rw [r]
    exact (family_test (one_family b cap) y _ (rows_small norm) tp).trans u
  exact fun a z r p q => five_cap (s := a.val) (t := z.val) (r := r.val)
    (p := p.val) (q := q.val) b v

end Sketch
end BGT.Gap.Power.Rotations
