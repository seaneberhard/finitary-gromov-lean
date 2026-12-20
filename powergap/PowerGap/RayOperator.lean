/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RayMass
public import PowerGap.SmallProjection

/-! A degree two estimate with the Hilbert–Schmidt mass of the input as a factor in the error. -/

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

variable [Nontrivial E]

theorem ray_input (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (nb : ‖B‖ ≤ 1) (fx : x ∈ (forbidden J K Q)ᗮ) :
    law.mean (fun U => ‖B (U⁻¹ x)‖^2) ≤
      ‖x‖^2 * (2*‖frame B‖^2 + dR E * (tower t 1164810)⁻¹) := by
  by_cases z : x = 0
  · simp [z,Law.mean_const]
  have p := norm_pos_iff.mpr z
  let y := ‖x‖⁻¹ • x
  have n : ‖y‖ = 1 := by
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),
      inv_mul_cancel₀ p.ne']
  have f (U : Rot E) : ‖B (U⁻¹ x)‖^2 = ‖x‖^2*‖B (U⁻¹ y)‖^2 := by
    have m : ‖x‖ • y = x := smul_inv_smul₀ p.ne' _
    rw [← mul_pow,← show ‖‖x‖ • B (U⁻¹ y)‖ = ‖x‖*‖B (U⁻¹ y)‖ by
      rw [norm_smul,Real.norm_of_nonneg p.le],← map_smul,← map_smul,m]
  simp_rw [f]
  rw [expect_scale]
  exact mul_le_mul_of_nonneg_left (ray_unit big h s dim n nb
    ((forbidden J K Q)ᗮ.smul_mem _ fx)) (sq_nonneg _)

theorem ray_operator (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (nb : ‖B‖ ≤ 1) (fc : ∀ x, C x ∈ (forbidden J K Q)ᗮ) :
    law.mean (fun U => ‖frame (B*op U⁻¹*C)‖^2) ≤
      ‖frame C‖^2 * (2*‖frame B‖^2 + dR E * (tower t 1164810)⁻¹) := by
  apply le_of_mul_le_mul_left _ (dR_pos (E := E))
  rw [← expect_scale,← mul_assoc,← vec_scale]
  let b := stdOrthonormalBasis ℝ E
  simp_rw [← vec_scale,vec_norm b]
  rw [expect_sum,sum_mul]
  exact sum_le_sum fun i _ => ray_input big h s dim nb (fc (b i))

omit [Nontrivial E] in
theorem ray_frame_adjoint (B : E →L[ℝ] E) : ‖frame (adjoint B)‖^2 = ‖frame B‖^2 := by
  rw [frame_square,frame_square,adjoint_adjoint,tau_comm]

omit [Nontrivial E] in
theorem ray_frame_cut (P : Submodule ℝ E) :
    ‖frame P.starProjection‖^2 ≤ dR P * (dR E)⁻¹ := by
  rw [frame_square,proj_adj]
  exact (le_abs_self _).trans (proj_thin P _ P.starProjection_norm_le)

end Sketch
end BGT.Gap.Power.Rotations
