/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramBessel
public import PowerGap.GramCut

/-! Contract in the unselected coordinates and sum over every available partner. -/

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

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem split_update {i : Vacant s} (a : D) (x : s → D) (y : Vacant s → D) :
    (splitSet s D).symm (x,update y i a) =
      update ((splitSet s D).symm (x,y)) i.val a := by
  let z := (splitSet s D).symm (x,y)
  have e : splitSet s D z = (x,y) := (splitSet _ _).apply_symm_apply _
  apply (splitSet s D).injective
  rw [(splitSet _ _).apply_symm_apply]
  apply Prod.ext
  · funext h
    have ne : h.val ≠ i.val := fun u => i.prop (u ▸ h.prop)
    change x h = update z i.val a h.val
    rw [update_of_ne ne]
    exact (congrArg (fun p => p.1 h) e).symm
  funext h
  change update y i a h = update z i.val a h.val
  by_cases u : h=i
  · subst h; rw [update_self,update_self]
  rw [update_of_ne u,update_of_ne (show h.val ≠ i.val from fun w => u (Subtype.ext w))]
  exact (congrArg (fun p => p.2 h) e).symm

omit [Fintype I] in
theorem cut_compress (q : Finset D) (s : Finset I) (T : (I → D) → ℝ)
    (M : D → D → ℝ) (i j : Vacant s) :
    table q s (compress M i.val j.val T) = compress M i j ∘ table q s T := by
  funext x y
  simp only [table,layout,Function.comp_apply,compress,LinearMap.coe_mk,AddHom.coe_mk,
    traceAt,split_update,← mul_div_assoc,mul_sum,mul_left_comm]

theorem vacant_frame [Nonempty D] (q : Finset D) (s : Finset I) (T : (I → D) → ℝ)
    (i : Vacant s) (M : D → D → ℝ) (rp : 0 ≤ r) (price : area M ≤ u)
    (cost : ∀ x : D → ℝ, energy (fun i => ∑ j, M i j*x j) ≤ r*energy x) :
    ∑ j ∈ univ.erase i, pureCut q s (compress M i.val j.val T) ≤
      (u+(Fintype.card I:ℝ)*r)^2*pureCut q s T := by
  let w := (univ : Finset (Vacant s)).erase i
  have k : w.card ≤ Fintype.card I := (card_le_univ _).trans (Fintype.card_subtype_le _)
  simp only [pureCut,cut_compress q s T M i]
  rw [← sum_attach (univ.erase i)]
  refine le_trans (frame_bound (Y := fun _ : ↥w => (Vacant s → D)) (fun j => compress M i j.val)
    (r := u+(w.card:ℝ)*r) (add_nonneg ((ap M).trans price) (mul_nonneg (Nat.cast_nonneg _) rp)) (fun v => ?_)
    (table q s T)) ?_
  · exact (sum_attach w (fun j => energy (compress M i j v))).trans_le
      (compress_bessel (notMem_erase i univ) M rp price cost v)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (add_nonneg ((ap M).trans price) (mul_nonneg (Nat.cast_nonneg _) rp))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k) rp)) 2) (mp _)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
