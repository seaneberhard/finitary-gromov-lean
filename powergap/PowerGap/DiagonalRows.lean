/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiagonalLift
public import PowerGap.GramPeel

/-! Omit a specified row and the corresponding column, keeping their two entries equal. -/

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

variable {s : Finset I}

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem peel_old (hi : i ∈ s) (a : D) (x : ↥(s.erase i) → D) (l : ↥(s.erase i)) :
    (peel D hi).symm (a,x) (rr hi l).val = x l :=
  congrArg (fun p => p.2 l) ((peel D hi).apply_symm_apply (a,x))

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem peel_new (hi : i ∈ s) (a : D) (x : ↥(s.erase i) → D) :
    (peel D hi).symm (a,x) ⟨i,hi⟩ = a :=
  congrArg Prod.fst ((peel D hi).apply_symm_apply (a,x))

def diagonalRows (D : Type) (hi : i ∈ s) :
    DiagonalLift (↥(s.erase i) ⊕ ↥(s.erase i)) (s ⊕ s) D where
  inc := Sum.map (fun l => (rr hi l).val) (fun l => (rr hi l).val)
  inj := by
    have p : Injective fun l => (rr hi l).val := Subtype.val_injective.comp (rr hi).injective
    rintro (l|l) (m|m) e <;> simp only [Sum.map_inl,Sum.map_inr,Sum.inl.injEq,
      Sum.inr.injEq,reduceCtorEq] at e ⊢ <;> exact p e
  fill a x := Sum.elim ((peel D hi).symm (a,x ∘ Sum.inl))
                        ((peel D hi).symm (a,x ∘ Sum.inr))
  keep := by
    rintro a x (l|l)
    · exact peel_old hi a (x ∘ Sum.inl) l
    exact peel_old hi a (x ∘ Sum.inr) l
  rest := by
    rintro (l|l)
    · by_cases e : l = ⟨i,hi⟩
      · subst l; exact Or.inr fun a x => peel_new hi a (x ∘ Sum.inl)
      exact Or.inl ⟨.inl ((rr hi).symm ⟨l,e⟩),rfl⟩
    by_cases e : l = ⟨i,hi⟩
    · subst l; exact Or.inr fun a x => peel_new hi a (x ∘ Sum.inr)
    exact Or.inl ⟨.inr ((rr hi).symm ⟨l,e⟩),rfl⟩

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
