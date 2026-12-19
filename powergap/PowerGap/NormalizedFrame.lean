/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ConjugateMoments

/-! Normalized Hilbert-Schmidt coordinates and the trace description of their inner product. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

def frame (X : E →L[ℝ] E) : E ⊗[ℝ] E := (√(dR E))⁻¹ • vec X

theorem vec_trace (X Y : E →L[ℝ] E) :
    ⟪vec X,vec Y⟫ = realTr (adjoint X*Y) := by
  let b := stdOrthonormalBasis ℝ E
  rw [pair_inner b,mat_vec,mat_vec,realTr_basis b]
  apply sum_congr rfl
  intro i _
  change _ = ⟪adjoint X (Y (b i)),b i⟫
  rw [adjoint_inner_left,real_inner_comm]

theorem vec_square (X : E →L[ℝ] E) :
    ‖vec X‖^2 = realTr (adjoint X*X) := by
  rw [← real_inner_self_eq_norm_sq,vec_trace]

theorem frame_inner (X Y : E →L[ℝ] E) :
    ⟪frame X,frame Y⟫ = tau (adjoint X*Y) := by
  unfold frame
  erw [real_inner_smul_left (vec X) _ (√(dR E))⁻¹,real_inner_smul_right (vec X) (vec Y),vec_trace,
    ← mul_assoc,← sq,inv_pow,Real.sq_sqrt (dR_nonneg E),tau_eq]

theorem frame_square (X : E →L[ℝ] E) : ‖frame X‖^2 = tau (adjoint X*X) := by
  rw [← real_inner_self_eq_norm_sq,frame_inner]

theorem frame_sub (X Y : E →L[ℝ] E) : frame (X-Y) = frame X - frame Y := by
  rw [frame,frame,frame,vec_sub,smul_sub]

theorem frame_small (X : E →L[ℝ] E) : ‖frame X‖ ≤ ‖X‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [frame_square,sq]
  refine (le_abs_self _).trans ((tau_bound _).trans ((norm_mul_le _ _).trans ?_))
  rw [adjoint.norm_map]

theorem frame_pair (U V : Rot E) :
    ⟪frame (op U),frame (op V)⟫ = tau (op (U⁻¹*V)) := by
  rw [frame_inner,adj_op_inv,map_mul op]

variable [Nontrivial E]

theorem frame_unit (U : Rot E) : ‖frame (op U)‖ = 1 := by
  have a : ‖frame (op U)‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,frame_pair,inv_mul_cancel,map_one,tau_one]
  nlinarith [norm_nonneg (frame (op U))]

theorem vec_to_frame (X : E →L[ℝ] E) : vec X = √(dR E) • frame X := by
  rw [frame,smul_smul,mul_inv_cancel₀ (Real.sqrt_pos_of_pos dR_pos).ne',one_smul]

theorem frame_large (X : E →L[ℝ] E) : ‖X‖ ≤ √(dR E)*‖frame X‖ := by
  have m := mat_op (vec X)
  rw [mat_vec,vec_to_frame,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)] at m
  exact m

theorem vec_scale (X : E →L[ℝ] E) : ‖vec X‖^2 = dR E*‖frame X‖^2 := by
  rw [vec_to_frame,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,
    Real.sq_sqrt (dR_nonneg _)]

omit [Nontrivial E] in
theorem frame_left (U : Rot E) (X : E →L[ℝ] E) : ‖frame (op U * X)‖ = ‖frame X‖ := by
  apply le_antisymm <;> apply le_of_sq_le_sq _ (norm_nonneg _) <;>
    rw [frame_square,frame_square,transpose_mul,mul_assoc,← mul_assoc (adjoint (op U)),
      adj_op_inv,← map_mul op,inv_mul_cancel,map_one,one_mul]

omit [Nontrivial E] in
theorem frame_right (U : Rot E) (X : E →L[ℝ] E) : ‖frame (X * op U)‖ = ‖frame X‖ := by
  apply le_antisymm <;> apply le_of_sq_le_sq _ (norm_nonneg _) <;>
    rw [frame_square,frame_square,transpose_mul,mul_assoc,tau_comm (adjoint (op U)),
      mul_assoc,mul_assoc,adj_op_inv,← map_mul op,mul_inv_cancel,map_one,mul_one]

end Sketch
end BGT.Gap.Power.Rotations
