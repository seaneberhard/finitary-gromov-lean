/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SmallProbe

/-! Split a Hilbert–Schmidt unit test into symmetric and skew parts. A compressed skew part has small operator norm with a rank loss controlled by the Hilbert–Schmidt norm. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {Y Z D X : F →L[ℝ] F} {Q T : Submodule ℝ F}
  {t k r : ℕ} {big : 6000001 ≤ t} {s ε : ℝ}
  {I : Type} {u : Finset I} {B : I → Rot F}

theorem vec_neg (X : F →L[ℝ] F) : vec (-X) = -vec X := by
  apply mat_injective
  rw [map_neg,mat_vec,mat_vec]

theorem half_vec (b : ‖vec X‖ ≤ 1) (c : ‖vec Y‖ ≤ 1) :
    ‖vec ((2:ℝ)⁻¹ • (X+Y))‖ ≤ 1 := by
  rw [vec_smul,vec_add,norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith only [norm_add_le (vec X) (vec Y),b,c]

theorem probe_parts (h : Fixed u B D ε) (b : ‖vec D‖ ≤ 1) :
    ∃ X Y : F →L[ℝ] F, D = X+Y ∧ X.toLinearMap.IsSymmetric ∧
      Fixed u B X ε ∧ ‖vec X‖ ≤ 1 ∧ adjoint Y = -Y ∧ ‖vec Y‖ ≤ 1 := by
  have v : ‖D‖ ≤ 1 := by simpa only [mat_vec] using (mat_op _).trans b
  have a : Controlled u B D ε := ⟨v,h⟩
  have w := (vec_adjoint D).le.trans b
  refine ⟨_,_,(half_sum D (adjoint D)).symm.trans (add_comm _ _),
    symm_half D,(a.half a.adj).fixed,half_vec b w,?_,half_vec b ?_⟩
  · rw [map_smulₛₗ,map_add,map_neg,adjoint_adjoint]
    simp [add_comm]
  · rw [vec_neg,norm_neg]
    exact w

theorem compress_loss (X : F →L[ℝ] F) (r : ℕ) (dim : finrank ℝ Q ≤ r) :
    RankError (X-Qᗮ.starProjection*(X*Qᗮ.starProjection)) (2*r) 0 := by
  have h : RankError (Q.starProjection*X) r 0 :=
    ⟨Q,_,dim,fun g => Q.starProjection_apply_mem (X g),by rw [sub_self,norm_zero]⟩
  let A := Qᗮ.starProjection*X
  have b : RankError (A*Q.starProjection) r 0 :=
    ⟨Q.map A.toLinearMap,_,(Submodule.finrank_map_le _ _).trans dim,
      fun g => Submodule.mem_map.mpr ⟨_,Q.starProjection_apply_mem g,rfl⟩,
      by rw [sub_self,norm_zero]⟩
  have y : X-Qᗮ.starProjection*(X*Qᗮ.starProjection) =
      Q.starProjection*X+A*Q.starProjection := by
    unfold A
    rw [show Qᗮ.starProjection = 1-Q.starProjection from Q.starProjection_orthogonal,
      ← mul_assoc,mul_sub _ 1 Q.starProjection,
      mul_one,sub_mul,one_mul]
    abel
  rw [y,two_mul]
  simpa only [zero_add] using h.add b

theorem compress_skew (sk : adjoint X = -X) (b : ‖vec X‖ ≤ 1)
    (p : 0 < ε) (room : 1 ≤ (r:ℝ)*ε^2) :
    ∃ W : F →L[ℝ] F, adjoint W = -W ∧ ‖W‖ ≤ ε ∧ ‖vec W‖ ≤ 1 ∧
      RankError (X-W) (2*r) 0 := by
  obtain ⟨P,d,m⟩ := small_singular (X := X) p (by
    rw [← vec_square]
    exact (pow_le_one₀ (norm_nonneg _) b).trans room)
  refine ⟨_,?_,?_,?_,compress_loss X r d⟩
  · rw [transpose_mul,transpose_mul,proj_adj,sk,mul_neg,neg_mul,mul_assoc]
  · exact (norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) Pᗮ.starProjection_norm_le).trans m)
  · exact (vec_left_contraction Pᗮ.starProjection_norm_le _).trans
      ((vec_right_contraction _ Pᗮ.starProjection_norm_le).trans b)

end Sketch
end BGT.Gap.Power.Rotations
