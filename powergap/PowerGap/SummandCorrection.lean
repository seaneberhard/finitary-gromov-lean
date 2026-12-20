/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandReflections
public import PowerGap.SummandPolar

/-! Correct simultaneously on a family of almost invariant summands using one polar factor. -/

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
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable {I : Type} [DecidableEq I] {s : Finset I} {R : I → Submodule ℝ E}

theorem summand_correction
    (comm : ∀ i ∈ s, ∀ j ∈ s, (R i).starProjection*(R j).starProjection =
      (R j).starProjection*(R i).starProjection)
    (cut : ∀ i ∈ s, commError (R i).starProjection U ≤ δ)
    (nn : 0 ≤ δ) (small : s.card*(2*δ) ≤ 1/2) :
    ∃ V : Rot E, ‖op U-op V‖ ≤ 4*s.card*δ ∧
      ∀ i ∈ s, op V*(R i).starProjection = (R i).starProjection*op V := by
  let f := fun i => (R i).reflection
  obtain ⟨A,p,q,w,_⟩ := symmetrize_family (s := s) (R := f)
    (fun i _ => refl_involution (R i))
    (fun i a j b => refl_commutes (comm i a j b))
    (fun i a => refl_estimate (cut i a))
  have low (v : E) : (1-s.card*(2*δ))*‖v‖ ≤ ‖A v‖ := by
    have b := ((A-op U).le_opNorm v).trans (mul_le_mul_of_nonneg_right q (norm_nonneg _))
    rw [sub_apply,op_apply,norm_sub_rev] at b
    have y := (norm_sub_norm_le _ _).trans b
    rw [U.norm_map] at y
    linarith only [y]
  obtain ⟨V,e,h⟩ := symmetric_polar A (by positivity) small (p.trans (norm_op U)) low
  refine ⟨V,?_,fun i a => h _ (proj_adj _) (refl_fixed (w i a))⟩
  rw [norm_sub_rev]
  exact (norm_sub_le_norm_sub_add_norm_sub _ A _).trans
    ((add_le_add e q).trans_eq (by ring))

theorem axes_commute [Fintype I] (b : OrthonormalBasis I ℝ E) (s t : Finset I) :
    (axis b s).starProjection*(axis b t).starProjection =
      (axis b t).starProjection*(axis b s).starProjection := by
  refine basis_ext b fun i => ?_
  rw [mul_apply_eq_comp,mul_apply_eq_comp,axis_proj,axis_proj,map_smul,map_smul,
    axis_proj,axis_proj,smul_comm]

end Sketch
end BGT.Gap.Power.Rotations
