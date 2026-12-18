/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CrossInsert
public import PowerGap.GroupedEnergy

/-! The rank factor is needed only for two summands supported on the same slot. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct ContinuousLinearMap
variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {V : Rot E}

variable {j k : I} {P : Submodule ℝ E} {M N : E ⊗[ℝ] E}

omit [FiniteDimensional ℝ E] in

theorem square_energy {A : Type} [Fintype A] {X : A → E} {r : ℝ} (p : 0 < r)
    (small : 2*(Fintype.card A:ℝ) ≤ r)
    (cross : ∀ i j, i ≠ j → r*|⟪X i,X j⟫| ≤ ‖X i‖*‖X j‖) :
    (∑ i, ‖X i‖^2) ≤ 2*‖∑ i, X i‖^2 := by
  classical
  have row (i : A) (_ : i ∈ univ) :
      r*‖X i‖^2 ≤ r*⟪X i,∑ j, X j⟫ + ‖X i‖*(∑ j, ‖X j‖) := by
    have entry (j : A) (_ : j ∈ univ) :
        (if j = i then r*‖X i‖^2 else 0) ≤ r*⟪X i,X j⟫ + ‖X i‖*‖X j‖ := by
      split
      next h => subst j; rw [real_inner_self_eq_norm_sq]; exact le_add_of_nonneg_right (by positivity)
      next h => linarith only [cross i j (Ne.symm h),
        mul_le_mul_of_nonneg_left (neg_le_abs ⟪X i,X j⟫) p.le]
    simpa only [sum_ite_eq',ite_eq_left (mem_univ _),sum_add_distrib,← mul_sum,
      ← inner_sum] using sum_le_sum entry
  have total := sum_le_sum row
  rw [← mul_sum,sum_add_distrib,← mul_sum,← sum_inner,real_inner_self_eq_norm_sq,← sum_mul,
    ← sq] at total
  have cs : (∑ i, ‖X i‖)^2 ≤ (Fintype.card A:ℝ) * ∑ i, ‖X i‖^2 := by
    simpa only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] using
      sum_mul_sq_le_sq_mul_sq univ (fun _ : A => (1:ℝ)) (fun i => ‖X i‖)
  apply le_of_mul_le_mul_left _ p
  linarith only [total,cs,mul_le_mul_of_nonneg_right small
      (by positivity : 0 ≤ ∑ i, ‖X i‖^2)]

theorem single_projected (jk : ScalarList J K) (P : Submodule ℝ E)
    (u : UnitIndex J K) (j : I) (X : Tail j D) :
    √(finrank ℝ E:ℝ)*‖firstOp P.starProjection (insertPair b c j (unitTensor J K u) X)‖ ≤
      √(finrank ℝ P:ℝ)*‖X‖ := by
  refine (mul_le_mul_of_nonneg_left (first_rank _ _) (by positivity)).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (insert_flat _ _ _ _ _) (by positivity)).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (norm_nonneg _) (unit_flat jk _)

theorem first_finite_sum {A : Type} [Fintype A] (W : A → E ⊗[ℝ] F) (P : Submodule ℝ E) :
    firstOp P.starProjection (∑ i, W i) = ∑ i, firstOp P.starProjection (W i) := by
  apply mat_injective
  apply ContinuousLinearMap.ext
  intro x
  simp only [first_apply,map_sum,sum_apply]

end Sketch
end BGT.Gap.Power.Rotations
