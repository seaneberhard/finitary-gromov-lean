/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LineScalar

/-! Fit a scalar separately on each direction, then compare across perpendicular lines. -/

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

theorem GoodColumns.at_unit (g : GoodColumns J K Q M w) (f : fieldLine J K x ≤ Qᗮ)
    (u : ‖x‖ = 1) : ∃ A, LineScalar J K A ∧ A x = (fieldLine J K x).starProjection (M x)
      ∧ ‖(M-A) x‖ ≤ w := by
  obtain ⟨A,a,l⟩ := line_scalar ((fieldLine J K x).starProjection_apply_mem (M x))
  refine ⟨A,a,l,?_⟩
  have i := g x f u
  rwa [offLine,starProjection_orthogonal_val,← l,← sub_apply] at i

theorem GoodColumns.fit (g : GoodColumns J K Q M w) (f : fieldLine J K x ≤ Qᗮ) :
    ∃ A, LineScalar J K A ∧ ‖(M-A) x‖ ≤ w*‖x‖ := by
  by_cases z : x = 0
  · refine ⟨_,⟨0,0,0,0,rfl⟩,?_⟩
    simp [z]
  have p := norm_pos_iff.mpr z
  have r : fieldLine J K (‖x‖⁻¹ • x) ≤ Qᗮ := by
    obtain ⟨a,b,c,d⟩ := fieldLine_le.mp f
    rw [fieldLine_le,map_smul,map_smul,map_smul]
    exact ⟨Qᗮ.smul_mem _ a,Qᗮ.smul_mem _ b,Qᗮ.smul_mem _ c,Qᗮ.smul_mem _ d⟩
  obtain ⟨A,a,_,l⟩ := g.at_unit r (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p.le),inv_mul_cancel₀ p.ne'])
  refine ⟨A,a,?_⟩
  rw [map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p.le),inv_mul_eq_div,
    div_le_iff₀ p] at l
  exact l

theorem LineScalar.project (b : LineScalar J K B)
    (e : A x = (fieldLine J K x).starProjection (M x))
    (f : C y = (fieldLine J K y).starProjection (M y))
    (perp : fieldLine J K y ≤ (fieldLine J K x)ᗮ)
    (err : ‖(M-B) (x-y)‖ ≤ r) (other : ‖(M-C) y‖ ≤ w) : ‖(A-B) x‖ ≤ r+w := by
  let L := fieldLine J K x
  have q := (L.norm_starProjection_apply_le _).trans err
  have t := (L.norm_starProjection_apply_le _).trans other
  have i := (norm_add_le _ _).trans (add_le_add q t)
  have c : L.starProjection (C y) = 0 :=
    by rw [starProjection_apply_eq_zero_iff,f]; exact perp (starProjection_apply_mem _ _)
  have u : L.starProjection (B y) = 0 := by
    rw [starProjection_apply_eq_zero_iff]; exact perp (b.mem y)
  have v : L.starProjection (B x) = B x := starProjection_eq_self_iff.mpr (b.mem x)
  change A x = L.starProjection (M x) at e
  rw [map_sub (M-B),map_sub,sub_apply,sub_apply,sub_apply,map_sub,map_sub,map_sub,
    u,c,v,← e,sub_zero,sub_add_cancel] at i
  exact i

end Sketch
end BGT.Gap.Power.Rotations
