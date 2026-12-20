/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiagonalLift

/-! A coefficient independent of two specified slots is represented on the remaining tensor factors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule Function

variable {I W D E : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : OrthonormalBasis D ℝ E} {Q : Submodule ℝ E}
  {q : Finset D} {J K : E →L[ℝ] E} {i : I}

omit [DecidableEq D] in
theorem ignored_tail [Nonempty D] (j : {a // a ≠ i}) (X : (I → D) → ℝ)
    (h : Ignores i X) (k : Ignores j.val X) :
    ∃ Y : Tail j D, ∀ x, deep j Y x = X x := by
  classical
  let a : D := Classical.choice ‹Nonempty D›
  let extend (z : {m : {l // l ≠ i} // m ≠ j} → D) (l : I) :=
    if p : l = i then a else if r : (⟨l,p⟩ : {l // l ≠ i}) = j then a else z ⟨⟨l,p⟩,r⟩
  let g z := X (extend z)
  refine ⟨vector (tails j D) g,fun x => ?_⟩
  let z : {m : {l // l ≠ i} // m ≠ j} → D := fun l => x l.val.val
  have e : extend z = update (update x i a) j.val a := by
    funext l
    by_cases u : l = i
    · subst l; simp [extend, update_of_ne j.prop.symm]
    by_cases v : l = j.val
    · subst l; simp [extend,j.prop]
    have r : (⟨l,u⟩ : {l // l ≠ i}) ≠ j := fun eq => v (congrArg Subtype.val eq)
    simp [extend,u,r,update_of_ne v,z]
  change ⟪vector _ g,tails j D z⟫ = _
  rw [vector_at]
  unfold g
  rw [e,k,h]

omit [DecidableEq D] in
theorem DiagonalLift.restrict_tail [Nonempty D] (f : DiagonalLift I W D)
    (a : D) (j : {l // l ≠ i}) (X : Tail (⟨f.inc j.val,f.inj.ne j.prop⟩ :
      {l // l ≠ f.inc i}) D) :
    ∃ Y : Tail j D, ∀ x, deep j Y x =
      deep (⟨f.inc j.val,f.inj.ne j.prop⟩ : {l // l ≠ f.inc i}) X (f.fill a x) := by
  let v : {l // l ≠ f.inc i} := ⟨f.inc j.val,f.inj.ne j.prop⟩
  obtain ⟨h,k⟩ := deep_ignores v X
  refine ignored_tail j (fun x => deep v X (f.fill a x)) ?_ ?_
  · intro x d
    simp only [f.update_fill]
    exact h _ _
  intro x d
  simp only [f.update_fill]
  exact k _ _

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
