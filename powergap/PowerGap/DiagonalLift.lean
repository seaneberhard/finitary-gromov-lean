/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramApprox
public import PowerGap.GramVector
public import PowerGap.PairSpace

/-! A diagonal restriction keeps the ordinary slots and fills the missing ones with one exceptional coordinate. -/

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

structure DiagonalLift (I W D : Type) where
  inc : I → W
  inj : Injective inc
  fill : D → (I → D) → (W → D)
  keep : ∀ a x l, fill a x (inc l) = x l
  rest : ∀ k, (∃ l, inc l = k) ∨ (∀ a x, fill a x k = a)

namespace DiagonalLift

variable (f : DiagonalLift I W D)

omit [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D] in
theorem injective (a : D) : Injective (f.fill a) := by
  intro x y h
  funext l
  rw [← f.keep a x l, ← f.keep a y l,h]

omit [Fintype I] [Fintype W] [Fintype D] [DecidableEq D] in
theorem update_fill (a : D) (x : I → D) (i : I) (d : D) :
    f.fill a (update x i d) = update (f.fill a x) (f.inc i) d := by
  funext k
  rcases f.rest k with ⟨l,rfl⟩|h
  · by_cases e : l = i
    · subst l; rw [f.keep,update_self,update_self]
    rw [f.keep,update_of_ne e,update_of_ne (f.inj.ne e),f.keep]
  by_cases e : k = f.inc i
  · rw [e,f.keep,update_self,update_self]
  rw [update_of_ne e,h,h]

end DiagonalLift

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
