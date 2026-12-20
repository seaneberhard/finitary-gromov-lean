/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiagonalMatrix
public import PowerGap.GramLinks

/-! A subset including the marked slot has zero good projection for the restricted tensor. -/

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

theorem gate_zero (S : Finset I) (hi : i ∈ S) (q : Finset D) (T : (I → D) → ℝ) :
    pureCut q S (slotGate qᶜ i T) = 0 := by
  have z (x : S → D) (y : Vacant S → D) : table q S (slotGate qᶜ i T) x y = 0 := by
    let j : S := ⟨i,hi⟩
    have e : (splitSet S D).symm (x,y) i = x j :=
      congrArg (fun p => p.1 j) ((splitSet S D).apply_symm_apply (x,y))
    rw [table,layout,slotGate,e,mask_first q j]
    by_cases p : x j ∈ q <;> simp [gate,p]
  simp [pureCut,mass,pair,area,energy,z]

theorem gate_energy (w : Finset D) (i : I) (T : (I → D) → ℝ) :
    energy (slotGate w i T) ≤ energy T := by
  refine sum_le_sum fun x _ => ?_
  by_cases p : x i ∈ w
  · simp [slotGate,gate,p]
  simp [slotGate,gate,p,sq_nonneg]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
