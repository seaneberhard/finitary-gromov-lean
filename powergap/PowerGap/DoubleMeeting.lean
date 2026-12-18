/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SlotTriples

/-! Only linearly many triples share two or more entries with a fixed triple. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I : Type} [Fintype I] [DecidableEq I]

def double_meets (a : SlotTriple I) : Finset (SlotTriple I) :=
  univ.filter fun b => 2 ≤ (a.val ∩ b.val).card

theorem double_meets_sym (a b : SlotTriple I) : b ∈ double_meets a ↔ a ∈ double_meets b := by
  simp only [double_meets,mem_filter,mem_univ,true_and,inter_comm]

theorem simple_meeting {a b : SlotTriple I} (h : b ∈ triple_meets a) (p : b ∉ double_meets a) :
    ∃ i, a.val ∩ b.val = {i} := by
  obtain ⟨i,v,w⟩ := not_disjoint_iff.mp (mem_filter.mp h).2
  have r := card_pos.mpr (show (a.val ∩ b.val).Nonempty from ⟨i,mem_inter.mpr ⟨v,w⟩⟩)
  simp only [double_meets,mem_filter,mem_univ,true_and] at p
  exact card_eq_one.mp (by omega)

theorem double_meets_count (a : SlotTriple I) :
    (double_meets a).card ≤ 3*Fintype.card I := by
  let T := fun s : Finset I => (univ : Finset I).image (fun i => insert i s)
  have inc : (double_meets a).image Subtype.val ⊆ (a.val.powersetCard 2).biUnion T := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨s,h,e⟩ := exists_subset_card_eq (mem_filter.mp hb).2
    have lef : s ⊆ a.val := h.trans inter_subset_left
    have rig : s ⊆ b.val := h.trans inter_subset_right
    obtain ⟨i,f⟩ := card_eq_one.mp (show (b.val \ s).card = 1 by
      rw [card_sdiff_of_subset rig,(mem_powersetCard.mp b.property).2,e])
    refine mem_biUnion.mpr ⟨_,mem_powersetCard.mpr ⟨lef,e⟩,mem_image.mpr ⟨i,mem_univ _,?_⟩⟩
    rw [← singleton_union,← f,sdiff_union_of_subset rig]
  rw [← card_image_of_injective _ Subtype.val_injective]
  refine (card_le_card inc).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (fun i (_ : i ∈ a.val.powersetCard 2) =>
    show (T i).card ≤ Fintype.card I from card_image_le.trans (card_univ.le))).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_powersetCard,(mem_powersetCard.mp a.property).2]
  rfl

end Sketch
end BGT.Gap.Power.Rotations
