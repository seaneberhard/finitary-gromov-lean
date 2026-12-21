/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceLie

/-! The sum of the transverse parts for a rotation and its adjoint gains the small global norm. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable {u : ℂ}

theorem SliceFit.gram (s : ScalarList J K) (p : 0 ≤ w)
    (a : SliceFit (forbidden J K Q)ᗮ J Y u h w) :
    SliceNorm (forbidden J K Q)ᗮ
      (adjoint (offset Y)*offset Y - adjoint (scaleMatrix J u)*scaleMatrix J u) (2*h*w) := by
  have e := a.action.mul ((adjoint.norm_map _).le.trans a.bound)
  have f := (a.star s).on_right a.norm p (scale_stable s Q _)
  have k := e.add f
  rw [map_sub,mul_sub,sub_mul,sub_add_sub_cancel] at k
  exact k.mono (by ring_nf; exact le_rfl)

theorem SliceFit.off_line (s : ScalarList J K) (p : 0 ≤ w)
    (a : SliceFit (forbidden J K Q)ᗮ J Y u h w)
    (m : fieldLine J K x ≤ Qᗮ) (n : ‖x‖ = 1) :
    ‖offLine J K (offset Y) x + offLine J K (adjoint (offset Y)) x‖ ≤ 2*h*w := by
  let L := fieldLine J K x
  let B := scaleMatrix J u
  have e : Lᗮ.starProjection ((adjoint B*B) x) = 0 := by
    rw [starProjection_apply_eq_zero_iff,orthogonal_orthogonal]
    have k : fieldLine J K (B x) ≤ L := by
      have t : B x ∈ L := scale_in_line _ _ _ _
      obtain ⟨g,h⟩ := field_stable s x
      exact fieldLine_le.mpr ⟨t,g _ t,h _ t,g _ (h _ t)⟩
    rw [mul_apply_eq_comp]
    change adjoint (scaleMatrix J u) (B x) ∈ L
    rw [scale_adj (field_skew s).1]
    exact k (scale_in_line _ _ _ _)
  have g := (Lᗮ.norm_starProjection_apply_le _).trans
    ((a.gram s p).unit (field_in_slice s m) n)
  have i : adjoint (offset Y)*offset Y = -(offset Y + adjoint (offset Y)) := by
    rw [offset,map_sub,adjoint_one,reverse_adj,sub_mul,mul_sub,← map_mul,inv_mul_cancel,
      map_one,mul_one,one_mul]
    abel
  change ‖Lᗮ.starProjection ((adjoint (offset Y)*offset Y - adjoint B*B) x)‖ ≤ _ at g
  rw [sub_apply,map_sub,e,sub_zero,i,neg_apply,map_neg,norm_neg,add_apply,map_add] at g
  exact g

end Sketch
end BGT.Gap.Power.Rotations
