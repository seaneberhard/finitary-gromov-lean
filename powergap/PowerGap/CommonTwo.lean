/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CutSets

/-! Bound the number of sets with two or more common slots at any order. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}

def common_two (a : CutSet I (m+1)) : Finset (CutSet I (m+1)) :=
  univ.filter fun b => 2 ≤ (a.val ∩ b.val).card

theorem common_two_sym (a b : CutSet I (m+1)) : b ∈ common_two a ↔ a ∈ common_two b := by
  simp only [common_two,mem_filter,mem_univ,true_and,inter_comm]

theorem common_one {a b : CutSet I (m+1)} (h : b ∈ degree_meets a) (p : b ∉ common_two a) :
    ∃ i, a.val ∩ b.val = {i} := by
  obtain ⟨i,v,w⟩ := not_disjoint_iff.mp (mem_filter.mp h).2
  have r := card_pos.mpr (show (a.val ∩ b.val).Nonempty from ⟨i,mem_inter.mpr ⟨v,w⟩⟩)
  simp only [common_two,mem_filter,mem_univ,true_and] at p
  exact card_eq_one.mp (by omega)

theorem common_two_count (a : CutSet I (m+1)) :
    (common_two a).card ≤ (m+2).choose 2*Fintype.card I^m := by
  let T := fun s : Finset I => ((univ : Finset I).powersetCard m).image (fun z => z ∪ s)
  have inc : (common_two a).image Subtype.val ⊆ (a.val.powersetCard 2).biUnion T := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨s,h,e⟩ := exists_subset_card_eq (mem_filter.mp hb).2
    have lef : s ⊆ a.val := h.trans inter_subset_left
    have rig : s ⊆ b.val := h.trans inter_subset_right
    have v : (b.val \ s).card = m := by
      rw [card_sdiff_of_subset rig,(mem_powersetCard.mp b.property).2,e]
      omega
    refine mem_biUnion.mpr ⟨_,mem_powersetCard.mpr ⟨lef,e⟩,mem_image.mpr
      ⟨_,mem_powersetCard.mpr ⟨subset_univ _,v⟩,sdiff_union_of_subset rig⟩⟩
  have lim (i : Finset I) : (T i).card ≤ Fintype.card I^m := by
    refine card_image_le.trans ?_
    rw [card_powersetCard,card_univ]
    exact Nat.choose_le_pow _ _
  rw [← card_image_of_injective _ Subtype.val_injective]
  refine (card_le_card inc).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (fun i (_ : i ∈ a.val.powersetCard 2) => lim i)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_powersetCard,(mem_powersetCard.mp a.property).2]
  rfl

end Sketch
end BGT.Gap.Power.Rotations
