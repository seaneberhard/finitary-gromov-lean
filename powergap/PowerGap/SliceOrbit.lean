/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceAlign
public import PowerGap.ActiveFamily
public import PowerGap.PlaneCommon
public import PowerGap.Rows

/-! A single scalar error is small on every translate of the initial subspace. -/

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
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable [Nontrivial E] {u v : ℂ} {s : ℕ} {δ ε g a : ℝ}

omit [Nontrivial E] in
theorem rotated_restriction (f : SliceNorm Qᗮ (op V-scaleMatrix J u) w)
    (s' : ScalarList J K) (dim : finrank ℝ Q + finrank ℝ Q < finrank ℝ E)
    (p : 0 ≤ w) (c : Commute J (op U))
    (d : SliceNorm Qᗮ (op (U⁻¹*V*U)-scaleMatrix J v) w) :
    ‖(op V-scaleMatrix J u)*op U*Qᗮ.starProjection‖ ≤ 3*w := by
  have a : NearOn V (scaleMatrix J u) (finrank ℝ Q) w := ⟨Q,le_rfl,f⟩
  have y := ((a.pull_phase U c.eq).align_scale d s' dim).restrict (by positivity)
  have e : scaleMatrix J u * op U = op U * scaleMatrix J u := by
    rw [scaleMatrix,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,c.eq,mul_add,
      mul_smul_comm,mul_smul_comm,mul_one]
  rw [← op_left U,← mul_assoc,mul_sub,← map_mul,← mul_assoc,
    mul_inv_cancel_left,map_mul,← e,← sub_mul] at y
  exact y

theorem good_displacement (Q : Submodule ℝ E) :
    ‖vec (Qᗮ.starProjection-1)‖^2 ≤ finrank ℝ Q := by
  have z := rows_bound Q 1
  rw [mul_one,norm_one,mul_one] at z
  rw [show Qᗮ.starProjection = 1-Q.starProjection from Q.starProjection_orthogonal,
    sub_right_comm,sub_self,vec_sub,norm_sub_rev,← vec_sub,sub_zero]
  exact (pow_le_pow_left₀ (norm_nonneg _) z 2).trans_eq (Real.sq_sqrt (by positivity))

end Sketch
end BGT.Gap.Power.Rotations
