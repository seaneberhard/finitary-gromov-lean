/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiagonalTail

/-! A pair linking a retained coordinate to an exceptional one vanishes after the ordinary projection. -/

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

set_option maxHeartbeats 700000 in
theorem DiagonalLift.slice_piece [Nonempty D] (f : DiagonalLift I W D)
    (s : ScalarList J K) (h : Aligned b q (forbidden J K Q))
    (a : D) (bad : a ∉ q)
    (p : {l // l ≠ f.inc i} × UnitIndex J K) (X : Tail p.1 D) :
    ∃ G ∈ inserts b (tails i D) J K, ∀ x,
      entries b i (firstOp (forbidden J K Q)ᗮ.starProjection G) x =
        mask q x * entries b (f.inc i)
          (insertPair b (tails (f.inc i) D) p.1 (unitTensor J K p.2) X) (f.fill a x) := by
  rcases p with ⟨⟨l,hl⟩,v⟩
  rcases f.rest l with ⟨r,rfl⟩|g
  · let j : {l // l ≠ i} := ⟨r,fun e => hl (congrArg f.inc e)⟩
    obtain ⟨Y,y⟩ := f.restrict_tail a j X
    refine ⟨_,insert_mem b (tails i D) j v (trim q j Y),fun x => ?_⟩
    rw [masked_entry h,trim_entry s h,insert_coordinates,insert_coordinates,term,term,y,
      f.keep,f.keep]
  refine ⟨0,(inserts b (tails i D) J K).zero_mem,fun x => ?_⟩
  have e0 : entries b i (firstOp (forbidden J K Q)ᗮ.starProjection 0) x = 0 := by rw [masked_entry h]; simp [entries]
  rw [e0]
  change (0:ℝ) = mask q x * entries b (f.inc i) (insertPair b (tails (f.inc i) D) (⟨l,hl⟩ : {k // k ≠ f.inc i})
    (unitTensor J K v) X) (f.fill a x)
  rw [insert_coordinates,term,f.keep,g a x,mask_first q i x]
  by_cases e : x i ∈ q
  · rw [block_entry s h v e bad,zero_mul,mul_zero]
  simp [gate,e]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
