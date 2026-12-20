/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FlatHarmonic
public import PowerGap.FiberGram
public import PowerGap.FirstMap

/-! The norm of the cross contraction is at most the product of the two operator norms. -/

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

theorem exact_slot_cross (pos : 0 < finrank ℝ E) (h : k ≠ j)
    (M N : E ⊗[ℝ] E) (X : Tail j D) (Y : Tail k D) :
    |⟪insertPair b c j M X,insertPair b c k N Y⟫| ≤
      ‖X‖*‖Y‖*(‖mat M‖*‖mat N‖) := by
  have dp : 0 < Fintype.card D := by rwa [← Module.finrank_eq_card_basis b.toBasis]
  have l := column_gram_bound (tailColumn b j Y) (tailColumn b k X)
    (mat M) (mat N) (Fintype.card D*‖Y‖) (Fintype.card D*‖X‖)
    (by positivity) (by positivity)
    (by rw [fiber_tail_energy,mul_pow]) (by rw [fiber_tail_energy,mul_pow])
  rw [fiber_gram b c h M N X Y,abs_mul,abs_of_nonneg (sq_nonneg _)] at l
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (Fintype.card D:ℝ)^2 by positivity)
  exact l.trans_eq (by ring)

theorem project_insert (P : Submodule ℝ E) (j : I) (M : E ⊗[ℝ] E) (X : Tail j D) :
    firstOp P.starProjection (insertPair b c j M X) =
      insertPair b c j (firstOp P.starProjection M) X := by
  apply mat_injective
  apply ContinuousLinearMap.ext
  intro x
  rw [← c.sum_repr x]
  simp only [map_sum,map_smul,first_apply,insert_entry]

theorem projected_norm (P : Submodule ℝ E)
    (M : E ⊗[ℝ] E) : ‖mat (firstOp P.starProjection M)‖ ≤ ‖mat M‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [first_apply]
  exact (P.norm_starProjection_apply_le _).trans ((mat M).le_opNorm _)

theorem projected_piece (pos : 0 < finrank ℝ E) (h : k ≠ j) (jk : ScalarList J K)
    (P : Submodule ℝ E) (u v : UnitIndex J K) (X : Tail j D) (Y : Tail k D) :
    (finrank ℝ E:ℝ)*|⟪firstOp P.starProjection (insertPair b c j (unitTensor J K u) X),
      firstOp P.starProjection (insertPair b c k (unitTensor J K v) Y)⟫| ≤ ‖X‖*‖Y‖ := by
  rw [project_insert,project_insert]
  refine (mul_le_mul_of_nonneg_left (exact_slot_cross b c pos h _ _ _ _) (by positivity)).trans ?_
  have a (i : UnitIndex J K) := (mul_le_mul_of_nonneg_left (projected_norm P (unitTensor J K i))
    (Real.sqrt_nonneg (finrank ℝ E:ℝ))).trans (unit_flat jk i)
  rw [mul_left_comm]
  refine mul_le_of_le_one_right (by positivity) ?_
  have g := mul_le_mul (a u) (a v) (by positivity) zero_le_one
  rw [one_mul] at g
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (by positivity)] at g
  exact g

end Sketch
end BGT.Gap.Power.Rotations
