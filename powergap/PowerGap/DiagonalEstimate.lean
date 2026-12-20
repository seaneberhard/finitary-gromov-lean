/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiagonalError

/-! Test the reduced tensor before restricting the omitted coordinates to their common diagonal. -/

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

theorem DiagonalLift.estimate [Nonempty D] (f : DiagonalLift I W D)
    (s : ScalarList J K) (h : Aligned b q (forbidden J K Q)) (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card ({a // a ≠ i} × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ))
    (room : 8*(4*(finrank ℝ (forbidden J K Q):ℝ)+Fintype.card
      ({a // a ≠ i} × UnitIndex J K)) ≤ (finrank ℝ E:ℝ))
    (T H : E ⊗[ℝ] Tail (f.inc i) D) (a : H ∈ inserts b (tails (f.inc i) D) J K) :
    energy (shadow q (f.contract q (entries b (f.inc i) T))) ≤
      8*links b J K i (shadow q (f.contract q (entries b (f.inc i) T))) +
      (Fintype.card D:ℝ)^2 * ‖firstOp Qᗮ.starProjection (T-H)‖^2 := by
  obtain ⟨G,g,eq⟩ := f.contracted s h H a
  have e := f.contract_error h T H G eq
  rw [energy_sub,entries_energy] at e
  simp only [masked_entry h, ← mul_assoc, overlap] at e
  linarith only [e, projected_large b s pos small room G g,
    test_insertions b s pos small (shadow q (f.contract q (entries b (f.inc i) T))) G g]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
