/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MatFrame

/-! A sharp bound for testing a tensor against a matrix supported on a small space of rows. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open ContinuousLinearMap TensorProduct InnerProductSpace Submodule
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {D Y : E →L[ℝ] E}
  {ι : Type} [Fintype ι]

theorem vec_add (D Y : E →L[ℝ] E) : vec (D+Y) = vec D + vec Y := by
  apply mat_injective
  rw [map_add,mat_vec,mat_vec,mat_vec]

theorem vec_sub (D Y : E →L[ℝ] E) : vec (D-Y) = vec D - vec Y := by
  apply mat_injective
  rw [map_sub,mat_vec,mat_vec,mat_vec]

theorem vec_smul (D : E →L[ℝ] E) (a : ℝ) : vec (a • D) = a • vec D := by
  apply mat_injective
  rw [map_smul,mat_vec,mat_vec]

theorem vec_inner (D : E →L[ℝ] E) (x y : E) :
    ⟪vec D,x ⊗ₜ[ℝ] y⟫ = ⟪adjoint D x,y⟫ := by
  rw [← mat_inner,mat_vec,adjoint_inner_left,real_inner_comm]

theorem rows_formula (P : Submodule ℝ E) (b : OrthonormalBasis ι ℝ P) (D : E →L[ℝ] E) :
    vec (P.starProjection*D) = ∑ i, ((b i):E) ⊗ₜ[ℝ] (adjoint D (b i)) := by
  apply mat_injective
  rw [mat_vec,map_sum]
  ext v
  rw [_root_.sum_apply]
  simp only [mat_pure,rankOne_apply,adjoint_inner_left]
  change ((P.orthogonalProjectionOnto (D v)):E) = _
  conv => lhs; rw [← b.sum_repr' (P.orthogonalProjectionOnto (D v))]
  have eq (i) : ⟪b i,P.orthogonalProjectionOnto (D v)⟫ = ⟪(b i:E),D v⟫ := by
    rw [← P.adjoint_subtypeL,adjoint_inner_right]
    rfl
  simp only [eq,Submodule.coe_sum,Submodule.coe_smul_of_tower]

theorem rows_sq (P : Submodule ℝ E) (b : OrthonormalBasis ι ℝ P) (D : E →L[ℝ] E) :
    ‖vec (P.starProjection*D)‖^2 = ∑ i, ‖adjoint D (b i)‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv => lhs; rhs; rw [rows_formula P b]
  rw [inner_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [vec_inner,transpose_mul,proj_adj]
  change ⟪adjoint D (P.starProjection (b i)),adjoint D (b i)⟫ = _
  rw [starProjection_mem_subspace_eq_self,real_inner_self_eq_norm_sq]

theorem rows_bound (P : Submodule ℝ E) (D : E →L[ℝ] E) :
    ‖vec (P.starProjection*D)‖ ≤ √(finrank ℝ P : ℝ)*‖D‖ := by
  let b := stdOrthonormalBasis ℝ P
  apply le_of_sq_le_sq _ (by positivity)
  rw [rows_sq P b,mul_pow,Real.sq_sqrt (by positivity)]
  have h (i) (_ : i ∈ univ) : ‖adjoint D (b i)‖^2 ≤ ‖D‖^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact ((adjoint D).le_opNorm (b i)).trans_eq (by
      rw [adjoint.norm_map,norm_coe,b.orthonormal.norm_eq_one,mul_one])
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum h

theorem rows_test (m : ∀ v, Y v ∈ P) (D : E →L[ℝ] E) :
    |⟪vec Y,vec D⟫| ≤ ‖vec Y‖*(√(finrank ℝ P : ℝ)*‖D‖) := by
  let b := stdOrthonormalBasis ℝ E
  have e : ⟪vec Y,vec D⟫ = ⟪vec Y,vec (P.starProjection*D)⟫ := by
    rw [pair_inner b,pair_inner b,mat_vec,mat_vec,mat_vec]
    apply sum_congr rfl
    intro i _
    change ⟪Y (b i), D (b i)⟫ = ⟪Y (b i), P.starProjection (D (b i))⟫
    have f : P.starProjection (Y (b i)) = Y (b i) :=
      starProjection_mem_subspace_eq_self (⟨_,m _⟩ : P)
    rw [← P.starProjection.adjoint_inner_left,proj_adj,f]
  rw [e,← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (rows_bound _ _) (norm_nonneg _))

end BGT.Gap.Power.Rotations
