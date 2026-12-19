/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramOperate

/-! The squared Hilbert–Schmidt norm charged to a pair is at most the rank fraction of its support. -/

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

theorem clip_column (b : OrthonormalBasis D ℝ E) (s : ScalarList J K)
    (pos : 0 < finrank ℝ E) (v : UnitIndex J K) (q : Finset D) (y : D) :
    energy (fun x => clipped q (colours b J K v) x y) ≤
      if y ∈ q then (finrank ℝ E:ℝ)⁻¹ else 0 := by
  by_cases h : y ∈ q
  · rw [ite_eq_left h]
    simpa [diag,energy] using clip_cost b s pos v q (diag y)
  simp [clipped,gate,h,energy]

theorem clip_area (b : OrthonormalBasis D ℝ E) (s : ScalarList J K)
    (pos : 0 < finrank ℝ E) (v : UnitIndex J K) (q : Finset D) :
    area (clipped q (colours b J K v)) ≤ (q.card:ℝ)*(finrank ℝ E:ℝ)⁻¹ := by
  rw [← area_flip]
  refine (sum_le_sum (s := univ) (fun y _ => clip_column b s pos v q y)).trans_eq ?_
  rw [← sum_filter,show univ.filter (fun y => y ∈ q) = q by ext;simp,sum_const,nsmul_eq_mul]

theorem clip_one (b : OrthonormalBasis D ℝ E) (s : ScalarList J K)
    (pos : 0 < finrank ℝ E) (v : UnitIndex J K) (q : Finset D) :
    area (clipped q (colours b J K v)) ≤ 1 := by
  have p : (q.card:ℝ) ≤ (finrank ℝ E:ℝ) :=
    Nat.cast_le.mpr ((card_le_univ q).trans_eq (finrank_eq_card_basis b.toBasis).symm)
  exact (clip_area b s pos v q).trans
    ((mul_le_mul_of_nonneg_right p (by positivity : (0:ℝ) ≤ (finrank ℝ E:ℝ)⁻¹)).trans_eq
      (mul_inv_cancel₀ (by positivity)))

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
