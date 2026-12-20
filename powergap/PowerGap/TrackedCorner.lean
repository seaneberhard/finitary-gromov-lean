/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Columns

/-! Track both the source and the target of a discarded subspace, so only a square block remains to record. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open Submodule ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {s u : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {δ ρ σ ε : ℝ} {i j : I}

variable [FiniteDimensional ℝ F]

theorem Tracks.off_diagonal (a : Tracks s A B L R δ) (x : i ∈ s) (dp : 0 ≤ δ)
    (v : (L.toLinearMap.range)ᗮ) :
    ‖R.toLinearMap.range.starProjection (A i v)‖ ≤ δ*‖v‖ := by
  let P := R.toLinearMap.range
  let w := P.starProjection (A i v)
  by_cases z : w = 0
  · change ‖w‖ ≤ _
    rw [z,norm_zero]
    exact mul_nonneg dp (norm_nonneg _)
  obtain ⟨y,hy⟩ := LinearMap.mem_range.mp (P.starProjection_apply_mem (A i v))
  let u := (B i).symm y
  have h : R (B i u) = w := by rw [show B i u = y from (B i).apply_symm_apply y];exact hy
  have m : ‖w‖ = ‖u‖ := by rw [← h,R.norm_map,(B i).norm_map]
  have e : ‖w-A i (L u)‖ ≤ δ*‖w‖ := by
    rw [m,norm_sub_rev,← h]
    exact a _ x u
  have k : ⟪A i (L u),A i v⟫ = 0 := by
    rw [LinearIsometryEquiv.inner_map_map]
    exact (mem_orthogonal _ _).mp v.prop (L u) ⟨u,rfl⟩
  change ‖w‖ ≤ _
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr z)
  calc
    ‖w‖*‖w‖ = ⟪w-A i (L u),A i v⟫ := by
      rw [inner_sub_left,k,sub_zero,← sq]
      have hw : w ∈ P := P.starProjection_apply_mem _
      conv => rhs; lhs; rw [← starProjection_eq_self_iff.mpr hw]
      rw [inner_starProjection_left_eq_right]
      exact (real_inner_self_eq_norm_sq w).symm
    _ ≤ ‖w-A i (L u)‖*‖A i v‖ := real_inner_le_norm _ _
    _ ≤ _ := by rw [(A i).norm_map,norm_coe,mul_right_comm];exact mul_le_mul_of_nonneg_right e (norm_nonneg _)

def cornerMap (P Q : Submodule ℝ F) (U : Rot F) : P →L[ℝ] Q :=
  Q.orthogonalProjectionOnto.comp (columns P U)

theorem corner_bound (P Q : Submodule ℝ F) (U : Rot F) :
    ‖cornerMap P Q U‖ ≤ 1 :=
  (opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) Q.orthogonalProjectionOnto_norm_le).trans (columns_le _ _))

theorem Tracks.corner_column (a : Tracks s A B L R δ) (x : i ∈ s) (y : j ∈ s)
    (dp : 0 ≤ δ) (ep : 0 ≤ ε)
    (corner : ‖cornerMap L.toLinearMap.rangeᗮ R.toLinearMap.rangeᗮ (A i)-
      cornerMap L.toLinearMap.rangeᗮ R.toLinearMap.rangeᗮ (A j)‖ ≤ ε) :
    ‖columns L.toLinearMap.rangeᗮ (A i)-columns L.toLinearMap.rangeᗮ (A j)‖ ≤ ε+2*δ := by
  refine opNorm_le_bound _ (by positivity) ?_
  intro v
  let P := L.toLinearMap.range
  let Q := R.toLinearMap.range
  have h : ‖Qᗮ.starProjection (A i v)-Qᗮ.starProjection (A j v)‖ ≤ ε*‖v‖ := by
    change ‖(cornerMap Pᗮ Qᗮ (A i)-cornerMap Pᗮ Qᗮ (A j)) v‖ ≤ _
    exact ((cornerMap Pᗮ Qᗮ (A i)-cornerMap Pᗮ Qᗮ (A j)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right corner (norm_nonneg _))
  change ‖A i v - A j v‖ ≤ _
  rw [← starProjection_add_starProjection_orthogonal (K := Q) (A i v),
    ← starProjection_add_starProjection_orthogonal (K := Q) (A j v),add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (a.off_diagonal x dp v) (a.off_diagonal y dp v))) h).trans_eq ?_)
  ring

end BGT.Gap.Power.Rotations
