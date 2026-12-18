/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Means
public import PowerGap.OffBlock

/-! A variable rotation of the exceptional projection. The norm of the difference is at most twice the displacement of the rotation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P Q : Submodule ℝ E} {X Y M Z : E →L[ℝ] E} {δ ρ ε θ : ℝ}
  {V : Rot E} {A : Finset (Rot E)} {law : Law E}

def tilted (P : Submodule ℝ E) (U : Rot E) : E →L[ℝ] E :=
  op U * P.starProjection * op U⁻¹

theorem tilted_bound (P : Submodule ℝ E) (U : Rot E) : ‖tilted P U‖ ≤ 1 := by
  rw [tilted,op_right,op_left]
  apply opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact P.norm_starProjection_apply_le _

theorem tilted_apply (P : Submodule ℝ E) (U : Rot E) (x : E) :
    tilted P U x = U (P.starProjection (U.symm x)) := rfl

theorem tilted_change (P : Submodule ℝ E) (U V : Rot E)
    (h : ‖op U-op V‖ ≤ ρ) : ‖tilted P U - tilted P V‖ ≤ 2*ρ := by
  have a : ‖P.starProjection‖ ≤ 1 := by simpa [tilted] using tilted_bound P 1
  have g : ‖op U⁻¹ - op V⁻¹‖ ≤ ρ := by
    change ‖op U.symm-op V.symm‖ ≤ ρ
    rw [← counit,← counit,← map_sub,adjoint.norm_map]
    exact h
  have e : tilted P U-tilted P V = (op U-op V)*P.starProjection*op U⁻¹ +
      op V*(P.starProjection*(op U⁻¹-op V⁻¹)) := by
    rw [tilted,tilted,sub_mul,sub_mul,← mul_assoc,mul_sub]
    abel
  rw [e,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [op_right]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) a).trans h)
  rw [op_left]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) a).trans g)

theorem tilted_shift (P : Submodule ℝ E) (V U : Rot E) :
    tilted P (V*U) = op V * tilted P U * op V⁻¹ := by
  simp only [tilted,mul_inv_rev,map_mul,mul_assoc]

end Sketch
end BGT.Gap.Power.Rotations
