/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiagonalLift

/-! Restricting a tensor to a specified slice does not increase the projected error. -/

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

theorem DiagonalLift.slice_point (f : DiagonalLift I W D)
    (h : Aligned b q (forbidden J K Q))
    (T : E ⊗[ℝ] Tail (f.inc i) D) (a : D) (x : I → D) :
    (mask q x * entries b (f.inc i) T (f.fill a x))^2 ≤
      (entries b (f.inc i) (firstOp Qᗮ.starProjection T) (f.fill a x))^2 := by
  by_cases k : x i ∈ q
  · have le : Q ≤ forbidden J K Q := le_trans le_sup_left le_sup_left
    have w : Qᗮ.starProjection (b (x i)) = b (x i) :=
      starProjection_eq_self_iff.mpr (orthogonal_le le (h.left _ k))
    have y (v : E) : ⟪Qᗮ.starProjection v,b (x i)⟫ = ⟪v,Qᗮ.starProjection (b (x i))⟫ :=
      Qᗮ.starProjection_isSymmetric _ _
    rw [entries,entries,first_apply,f.keep,y,w,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr (mask_abs _ _))
  rw [mask_first q i,gate,ite_eq_right k,zero_mul,zero_mul,zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

theorem DiagonalLift.slice_error (f : DiagonalLift I W D)
    (h : Aligned b q (forbidden J K Q))
    (T : E ⊗[ℝ] Tail (f.inc i) D) (a : D) :
    (∑ x, (mask q x * entries b (f.inc i) T (f.fill a x))^2) ≤
      ‖firstOp Qᗮ.starProjection T‖^2 := by
  rw [← entries_energy b,energy]
  refine (sum_le_sum (fun x _ => f.slice_point h T a x)).trans ?_
  let g y := (entries b (f.inc i) (firstOp Qᗮ.starProjection T) y)^2
  change ∑ x, g (f.fill a x) ≤ ∑ y, g y
  rw [← sum_image (f.injective a).injOn]
  exact sum_le_univ_sum_of_nonneg fun y => sq_nonneg _

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
