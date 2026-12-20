/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Marginal
public import PowerGap.PeakVector

/-! Two-slot reduction of a nearly fixed harmonic tensor. All remaining slots are bundled into an arbitrary real Hilbert space with its own orthogonal action. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open TensorProduct ContinuousLinearMap
open scoped RealInnerProductSpace

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
  {v w : E ⊗[ℝ] F}

theorem marginal_lip (x : ‖v‖ ≤ 1) (y : ‖w‖ ≤ 1) :
    ‖marginal v-marginal w‖ ≤ 2*‖v-w‖ := by
  have d : ‖mat v-mat w‖ ≤ ‖v-w‖ := by rw [← map_sub]; exact mat_op _
  have eq : marginal v - marginal w =
      (mat v-mat w).comp (adjoint (mat v)) + (mat w).comp (adjoint (mat v - mat w)) := by
    rw [map_sub,sub_comp,comp_sub]
    unfold marginal
    abel
  rw [eq,two_mul]
  apply (norm_add_le _ _).trans
  refine add_le_add ((opNorm_comp_le _ _).trans ?_) ((opNorm_comp_le _ _).trans ?_)
  · rw [adjoint.norm_map]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((mat_op _).trans x)).trans d
  rw [adjoint.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((mat_op _).trans y)).trans d

theorem marginal_comm (x : ‖v‖ ≤ 1) (U : Rot E) (V : Rot F) :
    commError (marginal v) U ≤ 2*‖v-congrIsometry U V v‖ := by
  rw [commError_as_conjugate]
  change ‖marginal v - act U (marginal v)‖ ≤ _
  rw [← marginal_move U V]
  exact marginal_lip x (((congrIsometry U V).norm_map _).le.trans x)

theorem mat_slice_le (u : E ⊗[ℝ] F ⊗[ℝ] G) {z : G} (p : ‖z‖ ≤ 1) :
    ‖mat (mat u z)‖ ≤ ‖mat (assocIsometry ℝ E F G u)‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro y
  rw [mat_slice]
  refine ((mat _).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [norm_tmul]
  exact mul_le_of_le_one_right (norm_nonneg _) p

end BGT.Gap.Power.Rotations
