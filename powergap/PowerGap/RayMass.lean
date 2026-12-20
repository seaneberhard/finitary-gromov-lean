/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RayMoment
public import PowerGap.NormalizedFrame

/-! The mean squared length of one vector outside the exceptional scalar span is bounded by the normalized Hilbert–Schmidt mass. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K B C : E →L[ℝ] E}
  {U V : Rot E} {x y z : E} {law : Law E} {t : ℕ}

set_option exponentiation.threshold 25000000

theorem ray_bessel (P : Submodule ℝ E) (x : E) :
    ∑ i, ⟪((stdOrthonormalBasis ℝ P) i : E),x⟫^2 ≤ ‖x‖^2 := by
  let b := stdOrthonormalBasis ℝ P
  have eq (i) : ⟪(b i:E),x⟫ = ⟪b i,P.orthogonalProjectionOnto x⟫ := by
    change _ = ⟪(b i:E),P.starProjection x⟫
    rw [← inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr (b i).prop]
  change ∑ i, ⟪(b i:E),x⟫^2 ≤ _
  simp_rw [eq]
  rw [b.sum_sq_inner_right]
  exact pow_le_pow_left₀ (norm_nonneg _) (P.norm_starProjection_apply_le x) _

theorem ray_sum (P : Submodule ℝ E) (B : E →L[ℝ] E) :
    ∑ i, ‖B ((stdOrthonormalBasis ℝ P) i)‖^2 ≤ ‖vec B‖^2 := by
  let b := stdOrthonormalBasis ℝ E
  have e : ‖vec (adjoint B)‖^2 = ‖vec B‖^2 := by
    rw [vec_square,vec_square,adjoint_adjoint,realTr_comm]
  simp_rw [ray_square_sum b B]
  rw [sum_comm,← e,vec_norm b]
  exact sum_le_sum fun _ _ => ray_bessel P _

theorem ray_total (P : Submodule ℝ E) (B : E →L[ℝ] E) (law : Law E) :
    ∑ i, law.mean (fun U => ‖B (U⁻¹ ((stdOrthonormalBasis ℝ P) i:E))‖^2) ≤ ‖vec B‖^2 := by
  rw [← expect_sum]
  apply Law.mean_le
  intro U
  refine (ray_sum P (B*op U⁻¹)).trans_eq ?_
  rw [vec_square,vec_square,transpose_mul,mul_assoc,realTr_comm,
    mul_assoc,adj_op_inv,mul_assoc B,← map_mul op,mul_inv_cancel,map_one,mul_one]

theorem ray_unit [Nontrivial E] (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (nx : ‖x‖ = 1) (nb : ‖B‖ ≤ 1) (fx : x ∈ (forbidden J K Q)ᗮ) :
    law.mean (fun U => ‖B (U⁻¹ x)‖^2) ≤
      2*‖frame B‖^2 + dR E * (tower t 1164810)⁻¹ := by
  let F := forbidden J K Q
  let P := (F ⊔ fieldLine J K x : Submodule ℝ E)ᗮ
  let b := stdOrthonormalBasis ℝ P
  have count : dR E ≤ 2*dR P := by
    have k : finrank ℝ F ≤ 4*finrank ℝ Q := forbidden_rank _ _ _
    have v := line_rank_le J K x
    have w := add_rank_bound F (fieldLine J K x)
    have z := finrank_add_finrank_orthogonal (F ⊔ fieldLine J K x : Submodule ℝ E)
    unfold dR P
    exact_mod_cast (by omega : finrank ℝ E ≤ 2*finrank ℝ ↥(F ⊔ fieldLine J K x : Submodule ℝ E)ᗮ)
  have e (i) :
      law.mean (fun U => ‖B (U⁻¹ x)‖^2) - dR E * (tower t 1164810)⁻¹ ≤
      law.mean (fun U => ‖B (U⁻¹ (b i:E))‖^2) := by
    have m : (b i:E) ∈ (forbidden J K Q)ᗮ :=
      orthogonal_le (show F ≤ F ⊔ fieldLine J K x from le_sup_left) (b i).prop
    have p : (b i:E) ∈ (fieldLine J K x)ᗮ :=
      orthogonal_le (show fieldLine J K x ≤ F ⊔ fieldLine J K x from le_sup_right) (b i).prop
    have k := ray_compare big h s nx (show ‖(b i:E)‖ = 1 from b.orthonormal.norm_eq_one i)
      nb (field_free s fx) (field_free s m) (perp_symmetry (field_orthogonal s p))
    exact sub_le_comm.mp k
  have a := (sum_le_sum (s := univ) (fun i _ => e i)).trans (ray_total P B law)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,vec_scale] at a
  have p : 0 < dR P := by linarith only [count,dR_pos (E := E)]
  apply le_of_mul_le_mul_left _ p
  unfold dR at *
  linarith only [a,mul_le_mul_of_nonneg_right count (sq_nonneg ‖frame B‖)]

end Sketch
end BGT.Gap.Power.Rotations
