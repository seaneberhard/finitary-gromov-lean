/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramOptionTrace

/-! Split the extra slot from any row set that contains it. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


variable (b : OrthonormalBasis D ℝ E) (v : (I → D) → E)

def included (S : Finset I) : Option S ≃ (↥(insertNone S)) where
  toFun
    | none => ⟨none,by simp⟩
    | some i => ⟨some i.val,some_mem_insertNone.mpr i.prop⟩
  invFun
    | ⟨none,_⟩ => none
    | ⟨some j,h⟩ => some ⟨j,some_mem_insertNone.mp h⟩
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_|j,h⟩ <;> rfl

def excluded (S : Finset I) : Vacant S ≃ Vacant (insertNone S) where
  toFun i := ⟨some i.val,fun h => i.prop (some_mem_insertNone.mp h)⟩
  invFun
    | ⟨none,h⟩ => False.elim (h (by simp))
    | ⟨some j,h⟩ => ⟨j,fun k => h (some_mem_insertNone.mpr k)⟩
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨_|j,h⟩
    · exact False.elim (h (by simp))
    rfl

def rowSlots (S : Finset I) (D : Type) : (insertNone S → D) ≃ D × (S → D) :=
  (Equiv.arrowCongr (included S).symm (Equiv.refl D)).trans (optionSlots _ _)

def colSlots (S : Finset I) (D : Type) : (Vacant (insertNone S) → D) ≃ (Vacant S → D) :=
  Equiv.arrowCongr (excluded S).symm (Equiv.refl D)

omit [Fintype I] [Fintype D] [DecidableEq I] in
theorem mask_option (q : Finset D) (S : Finset I) (x : insertNone S → D) :
    mask q x = gate q (rowSlots S D x).1 * mask q (rowSlots S D x).2 := by
  rw [mask,← (included S).prod_comp,Fintype.prod_option]
  rfl

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem split_option (S : Finset I) (x : insertNone S → D) (y : Vacant (insertNone S) → D) :
    (splitSet (insertNone S) D).symm (x,y) ∘ some =
      (splitSet S D).symm ((rowSlots S D x).2,colSlots S D y) := by
  have e := (splitSet (insertNone S) D).apply_symm_apply (x,y)
  apply (splitSet S D).injective
  rw [Equiv.apply_symm_apply]
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · exact congrArg (fun p => p.1 (included S (some i))) e
  exact congrArg (fun p => p.2 (excluded S j)) e

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
