/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramOutput

/-! Recover the screened purity sum in the original tensor indices. -/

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

theorem option_sum {β : ℝ} (p : 0 ≤ β) (h : Aligned b q P) :
    ∑ S ∈ (univ : Finset I).powerset.erase ∅, β^S.card*
        purity (splitSet S D) (screened q S (Pᗮ.starProjection ∘ v)) ≤
      weight β (surplus (mark none (values q (scalars b v)))) := by
  let f : Finset I → Finset (Option I) := fun S => S.map Function.Embedding.some
  let T := (univ : Finset I).powerset.erase ∅
  let g (S : Finset (Option I)) := β^S.card*surplus (mark none (values q (scalars b v))) S
  have w : ∑ B ∈ T.image f, g B ≤ ∑ B, g B := sum_le_sum_of_subset_of_nonneg
    (subset_univ _) fun B _ _ => mul_nonneg (pow_nonneg p _)
      (surplus_pos (mark_pos _ (values_pos q (scalars b v))) B)
  rw [sum_image (fun _ _ _ _ e => Finset.map_inj.mp e)] at w
  refine le_trans (le_of_eq ?_) w
  refine sum_congr rfl fun S hs => ?_
  have a : f S ≠ ∅ := by simpa [f] using (mem_erase.mp hs).1
  have c : none ∉ f S := by simp [f]
  have d : insert none (f S) = insertNone S := by
    ext o
    cases o <;> simp [f]
  dsimp only [g]
  rw [← scalar_purity b v S h,surplus,ite_eq_right a,mark,omitOne,ite_eq_right c,d]
  simp only [card_map]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
