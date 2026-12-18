/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SlotTriples

/-! A four-element set meets at most four times the cube of the number of available slots other four-element sets. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev SlotQuadruple (I : Type) [Fintype I] [DecidableEq I] := ↥((univ : Finset I).powersetCard 4)

def quadruple_meets (a : SlotQuadruple I) : Finset (SlotQuadruple I) :=
  univ.filter fun b => ¬Disjoint a.val b.val

theorem quadruple_meets_sym (a b : SlotQuadruple I) : b ∈ quadruple_meets a ↔ a ∈ quadruple_meets b := by
  simp only [quadruple_meets,mem_filter,mem_univ,true_and,disjoint_comm]

theorem quadruple_far_disjoint {a b : SlotQuadruple I} (h : b ∉ quadruple_meets a) : Disjoint a.val b.val := by
  simpa [quadruple_meets] using h

theorem slot_quadruple_count : Fintype.card (SlotQuadruple I) ≤ Fintype.card I ^ 4 := by
  rw [Fintype.card_coe,card_powersetCard,card_univ]
  exact Nat.choose_le_pow _ _

theorem quadruple_meets_count (a : SlotQuadruple I) :
    (quadruple_meets a).card ≤ 4*Fintype.card I^3 := by
  let T := fun i : I => ((univ : Finset I).powersetCard 3).image (fun s => insert i s)
  have inc : (quadruple_meets a).image Subtype.val ⊆ a.val.biUnion T := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨i,ia,ib⟩ := not_disjoint_iff.mp (mem_filter.mp hb).2
    have h : (b.val.erase i).card = 3 := by
      rw [card_erase_of_mem ib,(mem_powersetCard.mp b.property).2]
    exact mem_biUnion.mpr ⟨i,ia,mem_image.mpr ⟨_,mem_powersetCard.mpr
      ⟨subset_univ _,h⟩,insert_erase ib⟩⟩
  have lim (i : I) : (T i).card ≤ Fintype.card I^3 := by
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
