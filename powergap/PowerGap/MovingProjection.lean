/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TurnProjection

/-! Left comparison for a short law gives approximate commutation of the average projection. -/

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

theorem tilted_mean (law : Law E) (P : Submodule ℝ E) (V : Rot E) :
    law.mean (fun U => tilted P (V*U)) =
      op V * law.mean (tilted P) * op V⁻¹ := by
  simp only [Law.mean,tilted_shift,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]

theorem tilted_fix (P : Submodule ℝ E)
    (h : law.Compares A ρ ε ε) (p : 0 ≤ ρ) (q : 0 ≤ ε) :
    Fixed A id (law.mean (tilted P)) (2*ε+(1+ε)*(2*ρ)+2*ε) := by
  intro V hv
  have b :
      ‖law.mean (fun U => tilted P (V*U))-law.mean (tilted P)‖ ≤
        2*ε+(1+ε)*(2*ρ)+2*ε := by
    refine opNorm_le_of_unit_norm (by positivity) fun z hz => ?_
    have u (U) : ‖tilted P U z‖ ≤ 1 := (le_opNorm _ _).trans
      ((mul_le_of_le_one_right (by positivity) hz.le).trans (tilted_bound P U))
    have g (U W : Rot E) (d : ‖op U - op W‖ ≤ ρ) :
        ‖tilted P U z-tilted P W z‖ ≤ 2*ρ := by
      rw [← sub_apply]
      exact (le_opNorm _ _).trans
        ((mul_le_of_le_one_right (by positivity) hz.le).trans (tilted_change P U W d))
    simpa only [Law.mean,_root_.sum_apply,smul_apply,sub_apply] using
      h.vector q hv (f := fun U => tilted P U z) u g (by positivity)
  rw [tilted_mean,← op_right V,sub_mul,mul_assoc _ (op V⁻¹),← map_mul,inv_mul_cancel,
    map_one,mul_one,norm_sub_rev] at b
  exact b

theorem tilted_symmetric (law : Law E) (P : Submodule ℝ E) :
    (law.mean (tilted P)).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪law.mean (tilted P) x,y⟫ = ⟪x,law.mean (tilted P) y⟫
  simp only [Law.mean,_root_.sum_apply,smul_apply,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right]
  apply sum_congr rfl
  intro i _
  rw [tilted_apply,tilted_apply,← i.2.symm.inner_map_map (i.2 _) y,
    ← i.2.symm.inner_map_map x (i.2 _),LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.symm_apply_apply,inner_starProjection_left_eq_right]

theorem tilted_mean_norm (law : Law E) (P : Submodule ℝ E) :
    ‖law.mean (tilted P)‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans (le_trans ?_ law.total.le)
  apply sum_le_sum
  intro i hi
  rw [norm_smul,Real.norm_of_nonneg (law.pos i hi)]
  exact mul_le_of_le_one_right (law.pos i hi) (tilted_bound _ _)

end Sketch
end BGT.Gap.Power.Rotations
