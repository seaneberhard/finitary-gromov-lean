/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Rows

/-! A linear combination of the scalar list has all singular values equal. The statement includes the degenerate lists with one or both units zero. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open ContinuousLinearMap TensorProduct
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D J K : E →L[ℝ] E}

def Scaled (D : E →L[ℝ] E) := ∃ a : ℝ, 0 ≤ a ∧ adjoint D*D = a • 1

theorem Imaginary.scaled (j : Imaginary J) : Scaled J :=
  ⟨1,zero_le_one,by rw [j.gram,one_smul]⟩

theorem scaled_zero : Scaled (0 : E →L[ℝ] E) :=
  ⟨0,le_rfl,by rw [mul_zero,zero_smul]⟩

theorem adj_id : adjoint (1 : E →L[ℝ] E) = 1 := by rw [← star_eq_adjoint,star_one]

theorem scaled_one : Scaled (1 : E →L[ℝ] E) :=
  ⟨1,zero_le_one,by simp [adj_id]⟩

theorem Scaled.smul (h : Scaled D) (c : ℝ) : Scaled (c • D) := by
  obtain ⟨a,p,k⟩ := h
  refine ⟨c^2*a,by positivity,?_⟩
  rw [map_smulₛₗ,smul_mul_assoc,mul_smul_comm,k,smul_smul,smul_smul,sq]
  simp [mul_assoc]

theorem Scaled.add (j : Scaled J) (k : Scaled K) (cross : adjoint J*K = -(adjoint K*J)) :
    Scaled (J+K) := by
  obtain ⟨a,p,e⟩ := j
  obtain ⟨b,q,f⟩ := k
  refine ⟨a+b,add_nonneg p q,?_⟩
  rw [map_add,add_mul,mul_add,mul_add,cross,e,f,add_smul]
  abel

theorem Scaled.blend (j : Scaled J) (k : Scaled K)
    (sj : adjoint J = -J) (sk : adjoint K = -K)
    (anti : K*J = -(J*K)) (a b : ℝ) :
    Scaled (a • J+b • K) ∧ adjoint (a • J+b • K) = -(a • J+b • K) := by
  have l : adjoint (a • J) = -(a • J) := by rw [map_smulₛₗ,sj]; simp
  have r : adjoint (b • K) = -(b • K) := by rw [map_smulₛₗ,sk]; simp
  refine ⟨(j.smul a).add (k.smul b) ?_,by rw [map_add,l,r]; abel⟩
  rw [l,r,neg_mul,neg_mul,neg_neg,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,
    mul_smul_comm,anti,smul_neg,smul_neg,smul_comm]

theorem Scaled.plus_real (j : Scaled J) (sj : adjoint J = -J) (a : ℝ) :
    Scaled (a • (1 : E →L[ℝ] E) + J) := by
  apply (scaled_one.smul a).add j
  rw [sj,map_smulₛₗ,adj_id,smul_mul_assoc,mul_smul_comm]
  simp

theorem ScalarList.scaled (h : ScalarList J K) (a b c d : ℝ) :
    Scaled (((a • (1:E →L[ℝ] E) + b • J) + c • K) + d • (J*K)) := by
  rcases h with ⟨rfl,rfl⟩|⟨j,rfl⟩|⟨j,k,anti⟩
  · simpa using (scaled_one (E := E)).smul a
  · simpa using (j.scaled.smul b).plus_real
      (by rw [map_smulₛₗ,j.skew]; simp) a
  obtain ⟨w,sw⟩ := j.scaled.blend k.scaled j.skew k.skew anti b c
  have m := j.pair k (by rw [anti,neg_neg])
  have l : J*K*J = -(J*(J*K)) := by rw [mul_assoc,anti,mul_neg]
  have r : J*K*K = -(K*(J*K)) := by rw [← mul_assoc K J K,anti,neg_mul,neg_neg]
  have e : J*K*(b • J+c • K) = -((b • J+c • K)*(J*K)) := by
    rw [mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,l,r]
    simp [add_comm]
  obtain ⟨x,sx⟩ := w.blend m.scaled sw m.skew e 1 d
  rw [one_smul] at x sx
  rw [add_assoc (a • _),add_assoc (a • _)]
  exact x.plus_real sx a

theorem Scaled.hs (h : Scaled D) :
    √(finrank ℝ E:ℝ)*‖D‖ ≤ ‖vec D‖ := by
  obtain ⟨a,p,e⟩ := h
  have norm : ‖D‖^2 ≤ a := by
    rw [← norm_gram,e,norm_smul,Real.norm_of_nonneg p]
    exact mul_le_of_le_one_right p (opNorm_le_bound _ zero_le_one fun v => by simp)
  let b := stdOrthonormalBasis ℝ E
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [vec_norm b,mul_pow,Real.sq_sqrt (by positivity)]
  have step (i) (_ : i ∈ univ) : ‖D‖^2 ≤ ‖D (b i)‖^2 := by
    apply norm.trans
    rw [← real_inner_self_eq_norm_sq,← D.adjoint_inner_left]
    change _ ≤ ⟪(adjoint D*D) (b i),b i⟫
    rw [e,smul_apply,real_inner_smul_left]
    change _ ≤ a*⟪b i,b i⟫
    rw [real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,one_pow,mul_one]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum step

end BGT.Gap.Power.Rotations
