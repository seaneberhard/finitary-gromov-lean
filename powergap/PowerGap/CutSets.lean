/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SlotQuadruples

/-! An order k sum has at most k times the number of ordered strings of length k minus one meeting each summand. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}

abbrev CutSet (I : Type) [Fintype I] [DecidableEq I] (m : ℕ) := ↥((univ : Finset I).powersetCard (m+1))

def degree_meets (a : CutSet I m) : Finset (CutSet I m) :=
  univ.filter fun b => ¬Disjoint a.val b.val

theorem degree_meets_sym (a b : CutSet I m) : b ∈ degree_meets a ↔ a ∈ degree_meets b := by
  simp only [degree_meets,mem_filter,mem_univ,true_and,disjoint_comm]

theorem degree_far_disjoint {a b : CutSet I m} (h : b ∉ degree_meets a) : Disjoint a.val b.val := by
  simpa [degree_meets] using h

theorem slot_degree_count : Fintype.card (CutSet I m) ≤ Fintype.card I ^ (m+1) := by
  rw [Fintype.card_coe,card_powersetCard,card_univ]
  exact Nat.choose_le_pow _ _

theorem degree_meets_count (a : CutSet I m) :
    (degree_meets a).card ≤ (m+1)*Fintype.card I^m := by
  let T := fun i : I => ((univ : Finset I).powersetCard m).image (fun s => insert i s)
  have inc : (degree_meets a).image Subtype.val ⊆ a.val.biUnion T := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨i,ia,ib⟩ := not_disjoint_iff.mp (mem_filter.mp hb).2
    have h : (b.val.erase i).card = m := by
      simp only [card_erase_of_mem ib,(mem_powersetCard.mp b.property).2,Nat.add_sub_cancel]
    exact mem_biUnion.mpr ⟨i,ia,mem_image.mpr ⟨_,mem_powersetCard.mpr
      ⟨subset_univ _,h⟩,insert_erase ib⟩⟩
  have lim (i : I) : (T i).card ≤ Fintype.card I^m := by
    refine card_image_le.trans ?_
    rw [card_powersetCard,card_univ]
    exact Nat.choose_le_pow _ _
  rw [← card_image_of_injective _ Subtype.val_injective]
  refine (card_le_card inc).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (fun i (_ : i ∈ a.val) => lim i)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp a.property).2]
  rfl

end Sketch
end BGT.Gap.Power.Rotations
