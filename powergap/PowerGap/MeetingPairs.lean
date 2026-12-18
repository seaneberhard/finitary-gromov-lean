/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CrossedBlocks
public import PowerGap.TotalPurity

/-! For different pairs sharing a slot the cost is controlled by the operator norm on that single slot. -/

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

theorem meet_eq_one {a b : SlotPair I} (h : b ∈ meets a) (ne : a ≠ b) :
    ∃ i, a.val ∩ b.val = {i} := by
  have q := (mem_powersetCard.mp a.property).2
  have r := (mem_powersetCard.mp b.property).2
  have strict : a.val ∩ b.val ⊂ a.val := by
    refine ⟨inter_subset_left,fun s => ne (Subtype.ext ?_)⟩
    exact eq_of_subset_of_card_le (s.trans inter_subset_right) (by omega)
  obtain ⟨i,v,w⟩ := not_disjoint_iff.mp (mem_filter.mp h).2
  have p := card_pos.mpr (show (a.val ∩ b.val).Nonempty from ⟨i,mem_inter.mpr ⟨v,w⟩⟩)
  have l := card_lt_card strict
  exact card_eq_one.mp (by omega)

omit [FiniteDimensional ℝ E] [DecidableEq I] [Fintype I] in
theorem family_test {A : I → E →L[ℝ] E} (p : PosFamily A θ) (i : I)
    (x : E) (n : ‖x‖ ≤ 1) (tp : 0 ≤ θ) :
    ⟪A i x,x⟫ ≤ θ := by
  have y := (real_inner_le_norm (A i x) x).trans
    (mul_le_of_le_one_right (norm_nonneg _) n)
  have a := (pow_le_pow_left₀ ((p i).2.1 x) y 2).trans ((p i).2.2 x)
  by_contra! h
  rw [sq] at a
  exact (mul_lt_mul_of_pos_right h (tp.trans_lt h)).not_ge a

theorem meet_cap (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ θ)
    (tp : 0 ≤ θ) (p : 0 ≤ δ) (fit : θ ≤ δ^2) (a c : SlotPair I)
    (h : c ∈ meets a) (ne : a ≠ c) (f : Rows (I → D) E) :
    2*⟪block v a.val f,block v c.val f⟫ ≤
      δ*(⟪block v a.val f,f⟫+⟪block v c.val f,f⟫) := by
  obtain ⟨i,e⟩ := meet_eq_one h ne
  refine crossed_blocks p ?_ f
  rw [e]
  exact (family_test (one_family b cap) i _ (rows_small norm) tp).trans fit

end Sketch
end BGT.Gap.Power.Rotations
