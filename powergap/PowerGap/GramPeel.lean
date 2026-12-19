/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramCut

/-! Move one index from the row set to the traced coordinates of a flattening. -/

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

def rr (hi : i ∈ s) : ↥(s.erase i) ≃ {k : s // k ≠ ⟨i,hi⟩} where
  toFun j := ⟨⟨j.val,(mem_erase.mp j.prop).2⟩,fun h =>
    (mem_erase.mp j.prop).1 (congrArg Subtype.val h)⟩
  invFun j := ⟨j.val.val,mem_erase.mpr ⟨fun h => j.prop (Subtype.ext h),j.val.prop⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def cc (hi : i ∈ s) : Vacant s ≃ {j : Vacant (s.erase i) // j ≠ ⟨i,notMem_erase _ _⟩} where
  toFun j := ⟨⟨j.val,fun h => j.prop (mem_erase.mp h).2⟩,fun h =>
    j.prop ((congrArg Subtype.val h).symm ▸ hi)⟩
  invFun j := ⟨j.val.val,fun h => j.val.prop (mem_erase.mpr ⟨fun u => j.prop (Subtype.ext u),h⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def peel (D : Type) (hi : i ∈ s) : (s → D) ≃ D × (↥(s.erase i) → D) :=
  (splitAt (⟨i,hi⟩ : s) D).trans
    (Equiv.prodCongr (Equiv.refl D) (Equiv.arrowCongr (rr hi).symm (Equiv.refl D)))

def back (D : Type) (hi : i ∈ s) :
    (Vacant (s.erase i) → D) ≃ D × (Vacant s → D) :=
  (splitAt (⟨i,notMem_erase _ _⟩ : Vacant (s.erase i)) D).trans
    (Equiv.prodCongr (Equiv.refl D) (Equiv.arrowCongr (cc hi).symm (Equiv.refl D)))

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem move_layout (hi : i ∈ s) (T : (I → D) → ℝ)
    (x : s → D) (z : Vacant s → D) :
    layout s T x z =
      layout (s.erase i) T (peel D hi x).2 ((back D hi).symm ((peel D hi x).1,z)) := by
  let w := (splitSet s D).symm (x,z)
  have a : splitSet s D w = (x,z) := (splitSet _ _).apply_symm_apply _
  have l : (splitSet (s.erase i) D w).1 = (peel D hi x).2 := by
    funext j
    exact congrArg (fun p => p.1 ((rr hi j).val)) a
  have r : (splitSet (s.erase i) D w).2 = (back D hi).symm ((peel D hi x).1,z) := by
    apply (back D hi).injective
    rw [(back D hi).apply_symm_apply]
    exact Prod.ext (congrArg (fun p => p.1 ⟨i,hi⟩) a) (congrArg (fun p : (s → D) × (Vacant s → D) => p.2) a)
  rw [layout,layout,← l,← r,Prod.mk.eta,(splitSet _ _).symm_apply_apply]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
