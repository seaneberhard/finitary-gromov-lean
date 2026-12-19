/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramHide

/-! Put two selected coordinates first and control their replacement in the original array. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

variable [DecidableEq D] {q : Finset D} {s t : Finset I}

def twoFront (D : Type) (hi : i ∈ s) (hj : j ∈ s.erase i) :
    (s → D) ≃ (D × D) × (↥((s.erase i).erase j) → D) :=
  (peel D hi).trans ((Equiv.prodCongr (Equiv.refl _) (peel D hj)).trans
    (Equiv.prodAssoc _ _ _).symm)

def twoBack (D : Type) (hi : i ∈ s) (hj : j ∈ s.erase i) :
    (Vacant ((s.erase i).erase j) → D) ≃ (D × D) × (Vacant s → D) :=
  (back D hj).trans ((Equiv.prodCongr (Equiv.refl _) (back D hi)).trans
    (Equiv.prodAssoc _ _ _).symm)

omit [Fintype D] [Fintype I] [DecidableEq D] in
theorem front_update (hi : i ∈ s) (hj : j ∈ s.erase i) (x : s → D) (a b : D) :
    update (update x ⟨i,hi⟩ a) ⟨j,(mem_erase.mp hj).2⟩ b =
      (twoFront D hi hj).symm ((a,b),(twoFront D hi hj x).2) := by
  apply (twoFront D hi hj).eq_symm_apply.mpr
  let j' : s := ⟨j,(mem_erase.mp hj).2⟩
  let i' : s := ⟨i,hi⟩
  have ne : i' ≠ j' := fun h => (mem_erase.mp hj).1 (congrArg Subtype.val h.symm)
  apply Prod.ext
  · exact Prod.ext ((update_of_ne ne _ _).trans (update_self _ _ _)) (update_self _ _ _)
  funext k
  let v := ((rr hi ((rr hj k).val)).val)
  have d : v ≠ j' := fun h => (mem_erase.mp k.prop).1 (congrArg Subtype.val h)
  exact (update_of_ne d _ _).trans (update_of_ne (rr hi ((rr hj k).val)).prop _ _)

omit [Fintype D] [Fintype I] [DecidableEq D] in
theorem front_layout (hi : i ∈ s) (hj : j ∈ s.erase i)
    (x : s → D) (z : Vacant s → D) (a b : D) :
    update (update ((splitSet s D).symm (x,z)) i a) j b =
      (splitSet s D).symm ((twoFront D hi hj).symm ((a,b),(twoFront D hi hj x).2),z) := by
  let w := (splitSet s D).symm (x,z)
  have e : splitSet s D w = (x,z) := (splitSet _ _).apply_symm_apply _
  have g (k : s) : w k.val = x k := congrArg (fun p => p.1 k) e
  rw [← front_update]
  apply (splitSet s D).eq_symm_apply.mpr
  apply Prod.ext
  · funext k
    change update (update w i a) j b k.val = update (update x ⟨i,hi⟩ a) ⟨j,(mem_erase.mp hj).2⟩ b k
    by_cases h : j=k.val
    · rw [← h,update_self,show (⟨j,(mem_erase.mp hj).2⟩ : s) = k from Subtype.ext h,update_self]
    rw [update_of_ne (Ne.symm h),update_of_ne
      (show k ≠ (⟨j,(mem_erase.mp hj).2⟩ : s) from fun e => h (congrArg Subtype.val e.symm))]
    by_cases l : i=k.val
    · rw [← l,update_self,show (⟨i,hi⟩ : s) = k from Subtype.ext l,update_self]
    rw [update_of_ne (Ne.symm l),update_of_ne
      (show k ≠ (⟨i,hi⟩ : s) from fun e => l (congrArg Subtype.val e.symm)),g]
  funext k
  change update (update w i a) j b k.val = z k
  rw [update_of_ne (show k.val ≠ j from fun h => k.prop (h.symm ▸ (mem_erase.mp hj).2)),
    update_of_ne (show k.val ≠ i from fun h => k.prop (h.symm ▸ hi))]
  exact congrArg (fun p => p.2 k) e

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
