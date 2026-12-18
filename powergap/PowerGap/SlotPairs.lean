/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SlotExchange

/-! The number of two-element cuts meeting a fixed two-element cut is at most twice the order. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev SlotPair (I : Type) [Fintype I] [DecidableEq I] := ↥((univ : Finset I).powersetCard 2)

def meets (a : SlotPair I) : Finset (SlotPair I) :=
  univ.filter fun b => ¬Disjoint a.val b.val

theorem meets_sym (a b : SlotPair I) : b ∈ meets a ↔ a ∈ meets b := by
  simp only [meets,mem_filter,mem_univ,true_and,disjoint_comm]

theorem far_disjoint {a b : SlotPair I} (h : b ∉ meets a) : Disjoint a.val b.val := by
  simpa [meets] using h

theorem slot_pair_count : Fintype.card (SlotPair I) ≤ Fintype.card I ^ 2 := by
  rw [Fintype.card_coe,card_powersetCard,card_univ]
  exact Nat.choose_le_pow _ _

omit [Fintype I] in
theorem pair_at {i : I} {s : Finset I} (h : s.card = 2) (u : i ∈ s) :
    ∃ j : I, {i,j} = s := by
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp h
  simp only [mem_insert,mem_singleton] at u
  rcases u with rfl | rfl
  · exact ⟨y,rfl⟩
  · exact ⟨x,pair_comm _ _⟩

theorem meets_count (a : SlotPair I) : (meets a).card ≤ 2*Fintype.card I := by
  let T := fun i : I => univ.image (fun j : I => ({i,j} : Finset I))
  have inc : (meets a).image Subtype.val ⊆ a.val.biUnion T := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨i,ia,ib⟩ := not_disjoint_iff.mp (mem_filter.mp hb).2
    obtain ⟨j,e⟩ := pair_at (mem_powersetCard.mp b.property).2 ib
    exact mem_biUnion.mpr ⟨i,ia,mem_image.mpr ⟨j,mem_univ _,e⟩⟩
  rw [← card_image_of_injective _ Subtype.val_injective]
  refine (card_le_card inc).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (fun i (_ : i ∈ a.val) => (card_image_le (f := fun j : I =>
    ({i,j} : Finset I)) (s := univ)).trans (card_univ.le))).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp a.property).2]
  rfl

end Sketch
end BGT.Gap.Power.Rotations
