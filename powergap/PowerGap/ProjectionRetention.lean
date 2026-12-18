/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MovingProjection

/-! Express the remaining sum of squares after one more projection as a linear test of that projection. -/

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

theorem tilted_inner (P : Submodule ℝ E) (U : Rot E) (x : E) :
    ⟪x,tilted P U x⟫ = ‖tilted P U x‖^2 := by
  rw [tilted_apply,← U.symm.inner_map_map x (U _),LinearIsometryEquiv.symm_apply_apply,
    U.norm_map,← real_inner_self_eq_norm_sq,inner_starProjection_left_eq_right]
  rw [starProjection_eq_self_iff.mpr (P.starProjection_apply_mem _)]

theorem tilted_test (P : Submodule ℝ E) (U : Rot E) (X : E →L[ℝ] E) :
    ⟪vec X,vec (tilted P U * X)⟫ = ‖vec (tilted P U * X)‖^2 := by
  let b := stdOrthonormalBasis ℝ E
  rw [pair_inner b,mat_vec,mat_vec,vec_norm b]
  exact sum_congr rfl fun _ _ => tilted_inner P U _

theorem tilted_rank (P : Submodule ℝ E) (U : Rot E) :
    ‖vec (tilted P U)‖^2 ≤ (finrank ℝ P:ℝ) := by
  have e : ‖vec (tilted P U)‖^2 = ‖vec (P.starProjection * op U⁻¹)‖^2 := by
    let b := stdOrthonormalBasis ℝ E
    rw [vec_norm b,vec_norm b]
    refine sum_congr rfl fun i _ => ?_
    rw [tilted_apply,U.norm_map]
    rfl
  rw [e]
  refine (pow_le_pow_left₀ (by positivity) ((rows_bound P _).trans
    (mul_le_of_le_one_right (by positivity) (norm_op U⁻¹))) 2).trans_eq ?_
  exact Real.sq_sqrt (by positivity)

theorem tilted_average (law : Law E) (P : Submodule ℝ E) (X : E →L[ℝ] E) :
    ⟪vec X,vec (law.mean (tilted P)*X)⟫ =
      law.mean (fun U => ‖vec (tilted P U * X)‖^2) := by
  let b := stdOrthonormalBasis ℝ E
  simp_rw [← tilted_test]
  simp only [Law.mean,pair_inner b,mat_vec,Finset.sum_mul,smul_mul_assoc,_root_.sum_apply,
    smul_apply,inner_sum,real_inner_smul_right,smul_eq_mul,mul_sum]
  rw [sum_comm]

end Sketch
end BGT.Gap.Power.Rotations
