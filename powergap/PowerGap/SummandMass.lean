/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RotationMean
public import PowerGap.Marginal

/-! A cluster on a set of orthonormal columns forces a large score of the original mean. -/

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


open TensorProduct
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem vec_rect_adjoint (X : F →L[ℝ] E) : ‖vec (adjoint X)‖ = ‖vec X‖ := by
  rw [← mat_vec X,← mat_swap,vec_mat,vec_mat]
  exact (commIsometry ℝ E F).norm_map _

theorem vec_restriction (L : F →ₗᵢ[ℝ] E) (X : E →L[ℝ] E) :
    ‖vec (X.comp L.toContinuousLinearMap)‖^2 ≤ ‖vec X‖^2 := by
  rw [← vec_rect_adjoint,adjoint_comp,← vec_rect_adjoint X]
  let e := stdOrthonormalBasis ℝ E
  rw [vec_norm e,vec_norm e]
  have h := (adjoint.norm_map L.toContinuousLinearMap).le.trans L.norm_toContinuousLinearMap_le
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    (((adjoint L.toContinuousLinearMap).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) h)) _

variable {I : Type} [Fintype I] {s : Finset I}
theorem score_columns [Nontrivial E] (L : F →ₗᵢ[ℝ] E) (b : OrthonormalBasis I ℝ F)
    (h : ∀ i ∈ s, 1/2 ≤ ‖rotMean D (L (b i))‖) :
    (s.card:ℝ) ≤ 4*(dR E*meanScore D) := by
  have f := vec_restriction L (rotMean D)
  rw [vec_norm b,vec_scale] at f
  have a := sum_le_sum (s := s) (fun i hi => pow_le_pow_left₀ (by norm_num) (h i hi) 2)
  rw [sum_const,nsmul_eq_mul] at a
  have z := a.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun _ _ _ => sq_nonneg _)).trans f)
  unfold meanScore
  linarith only [z]

end Sketch
end BGT.Gap.Power.Rotations
