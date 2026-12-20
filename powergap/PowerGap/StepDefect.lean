/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.StepMix
public import PowerGap.RayScore

/-! On an exceptional space fixed pointwise to tolerance δ, the squared displacement costs O(δ²). -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U W X Y Z : Rot E} {B M A C J K : E →L[ℝ] E} {law : Law E} {r : ℝ}
  {P Q : Submodule ℝ E}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t i h k : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 25000000

omit [DecidableEq (Rot E)]

theorem step_identity (X Y U : Rot E) :
    tau (defect Y*spun (defect X) U) = ‖frame ((op Y-1)*op U*(op X⁻¹-1))‖^2 := by
  rw [← defect_inv X,frame_square,transpose_mul,transpose_mul,mul_assoc,
    tau_comm (adjoint (op X⁻¹-1)),mul_assoc (adjoint (op U)) (adjoint (op Y-1)),
    mul_assoc (op Y-1),← mul_assoc (adjoint (op Y-1)),defect_right,
    mul_assoc (adjoint (op U)),tau_comm (adjoint (op U))]
  simp only [spun,defect,mul_assoc]

theorem step_input [Nontrivial E] (h : ∀ v ∈ P, ‖X v-v‖ ≤ δ*‖v‖) (p : 0 ≤ δ) :
    ‖frame (P.starProjection*(op X⁻¹-1))‖^2 ≤ δ^2 := by
  rw [← ray_frame_adjoint,transpose_mul,map_sub,adj_op_inv,inv_inv,adjoint_one,proj_adj]
  refine pow_le_pow_left₀ (norm_nonneg _) ((frame_small _).trans ?_) _
  refine opNorm_le_bound _ p fun v => ?_
  exact (h _ (P.starProjection_apply_mem v)).trans
    (mul_le_mul_of_nonneg_left (P.norm_starProjection_apply_le _) p)

theorem step_half (M : E →L[ℝ] E) :
    ‖frame ((1/2:ℝ) • M)‖^2 = (1/4:ℝ)*‖frame M‖^2 := by
  rw [frame,vec_smul,smul_comm,← frame,norm_smul,Real.norm_of_nonneg (by norm_num),mul_pow]
  ring

omit [FiniteDimensional ℝ E] in
theorem step_bound (Y : Rot E) : ‖(1/2:ℝ) • (op Y-1)‖ ≤ 1 := by
  have b : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := by simpa only [map_one] using norm_op (1 : Rot E)
  rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith only [norm_sub_le (op Y) 1,norm_op Y,b]

theorem step_discard (B : E →L[ℝ] E) (p : ‖B‖ ≤ 1) (U : Rot E)
    (small : ‖frame (P.starProjection*C)‖^2 ≤ δ^2) :
    ‖frame (B*op U*C)‖^2 ≤ 2*‖frame (B*op U*(Pᗮ.starProjection*C))‖^2 + 2*δ^2 := by
  have v := (ray_frame_left (mul_small p (norm_op U)) _).trans small
  let x := frame (B*op U*C)
  let y := frame (B*op U*(P.starProjection*C))
  have e : frame (B*op U*(Pᗮ.starProjection*C)) = x-y := by
    rw [show Pᗮ.starProjection = 1-P.starProjection from P.starProjection_orthogonal,sub_mul,one_mul,mul_sub,frame_sub]
  rw [e]
  change ‖x‖^2 ≤ _
  change ‖y‖^2 ≤ _ at v
  have a := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le x y) 2
  rw [sq_abs] at a
  nlinarith only [v,a,sq_nonneg (‖x‖-2*‖y‖)]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
