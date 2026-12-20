/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CoreSides
public import PowerGap.SkewCut

/-! On the high spectral subspace of AA* a left approximate identity acts almost trivially. -/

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

theorem co_plane (small : ‖vec (A-1)‖^2 ≤ 10*r)
    (low : ‖adjoint A * Pᗮ.starProjection‖ ≤ 1/2) :
    finrank ℝ Pᗮ ≤ 160*r := by
  have z : ‖vec (adjoint A-1)‖^2 ≤ 10*r := by
    rwa [← (show adjoint (1:E →L[ℝ] E) = 1 from adj_id),
      ← map_sub,vec_adjoint]
  obtain ⟨Q,h,q⟩ := core_cut z
  by_contra! more
  have a := P.finrank_add_finrank_orthogonal
  obtain ⟨x,u,w⟩ := perp_unit ((add_rank_bound P Q).trans_lt (by omega))
  have f := orthogonal_le (show P ≤ P ⊔ Q from le_sup_left) u
  have k := orthogonal_le (show Q ≤ P ⊔ Q from le_sup_right) u
  have y := ((adjoint A * Pᗮ.starProjection).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right low (norm_nonneg _))
  have v := (((adjoint A-1) * Qᗮ.starProjection).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right q (norm_nonneg _))
  rw [mul_apply_eq_comp,starProjection_eq_self_iff.mpr f,w,mul_one] at y
  rw [mul_apply_eq_comp,starProjection_eq_self_iff.mpr k,sub_apply,one_apply_eq_self,
    w,mul_one,norm_sub_rev] at v
  have c := norm_sub_le_norm_sub_add_norm_sub x (adjoint A x) 0
  rw [sub_zero,sub_zero] at c
  linarith only [y,v,w,c]

theorem active_projection (cut : HighCut (adjoint F*F) P B g)
    (small : ‖F‖ ≤ 1) (fix : ‖A * adjoint F‖ ≤ δ) :
    ‖A * P.starProjection‖ ≤ δ*g⁻¹*g⁻¹ := by
  have e := cut.commutes (X := adjoint F*F) rfl
  rw [← cut.normalize,e,← mul_assoc,← mul_assoc,← mul_assoc]
  have h := (norm_mul_le (A*adjoint F) F).trans
    ((mul_le_of_le_one_right (norm_nonneg _) small).trans fix)
  have k := (norm_mul_le (A*adjoint F*F) B).trans
    (mul_le_mul h cut.bound (norm_nonneg _) ((norm_nonneg _).trans h))
  exact (norm_mul_le _ _).trans (mul_le_mul k cut.bound (norm_nonneg _)
    ((norm_nonneg _).trans k))

end Sketch
end BGT.Gap.Power.Rotations
