/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LiftMarginal
public import PowerGap.PositiveSum

/-! Quadratic forms of covariance operators on column vectors and a test of the operator norm by real bilinear forms. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

variable {s t r : Finset I} {v : (I → D) → E} {e : (I → D) ≃ U × V}

theorem raw_at (v : X → E) (x : E) :
    mat (raw v) x = ∑ y, ⟪v y,x⟫ • v y := by
  simp only [raw,map_sum,_root_.sum_apply,mat_pure,rankOne_apply]

theorem raw_energy (v : X → E) (x : E) :
    ⟪mat (raw v) x,x⟫ = ∑ y, ⟪v y,x⟫^2 := by
  rw [raw_at]
  simp only [sum_inner,real_inner_smul_left,sq]

theorem raw_bound (v : X → E) (x : E) (ub : ‖mat (raw v)‖ ≤ δ) :
    ∑ y, ⟪v y,x⟫^2 ≤ δ*‖x‖^2 := by
  rw [← raw_energy]
  refine (real_inner_le_norm _ _).trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (((mat (raw v)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ub (norm_nonneg _))) (norm_nonneg _)

theorem raw_small (v : X → E) (norm : ∑ x, ‖v x‖^2 ≤ 1) : ‖mat (raw v)‖ ≤ 1 := by
  have t : ‖mat (raw v)‖^2 ≤ ‖mat (raw v)‖ :=
    (pow_le_pow_left₀ (norm_nonneg _) (mat_op _) 2).trans
      ((raw_sq v).trans (mul_le_of_le_one_right (norm_nonneg _) norm))
  nlinarith only [t]

theorem raw_square (v : X → E) (x : E) (ub : ‖mat (raw v)‖ ≤ θ) :
    ‖mat (raw v) x‖^2 ≤ θ*⟪mat (raw v) x,x⟫ := by
  let A := mat (raw v)
  have a : ‖A x‖^2 = ∑ y, ⟪v y,x⟫ * ⟪v y,A x⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; unfold A; rw [raw_at]
    simp only [sum_inner,real_inner_smul_left]
  have c := Finset.sum_mul_sq_le_sq_mul_sq univ (fun y => ⟪v y,x⟫) (fun y => ⟪v y,A x⟫)
  rw [← a] at c
  have b := c.trans (mul_le_mul_of_nonneg_left (raw_bound v (A x) ub)
    (sum_nonneg fun _ _ => sq_nonneg _))
  rw [← raw_energy] at b
  by_cases z : ‖A x‖^2 = 0
  · change ‖A x‖^2 ≤ _
    rw [z,raw_energy]
    exact mul_nonneg ((norm_nonneg _).trans ub) (sum_nonneg fun _ _ => sq_nonneg _)
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (sq_nonneg ‖A x‖) (Ne.symm z))
  rw [sq (‖A x‖^2),← mul_assoc,mul_comm _ θ] at b
  exact b

omit [FiniteDimensional ℝ E] in
theorem bilinear_cap (A : E →L[ℝ] E) (dp : 0 ≤ δ)
    (b : ∀ f g, 2*⟪A f,g⟫ ≤ δ*(‖f‖^2+‖g‖^2)) : ‖A‖ ≤ δ := by
  refine opNorm_le_of_unit_norm dp fun x one => ?_
  have h := b (‖A x‖ • x) (A x)
  rw [map_smul,real_inner_smul_left,real_inner_self_eq_norm_sq,norm_smul,one,mul_one,
    Real.norm_of_nonneg (norm_nonneg _)] at h
  by_cases z : ‖A x‖ = 0
  · exact z.le.trans dp
  apply le_of_mul_le_mul_right _ (pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm z)) 2)
  linarith only [h]

end Sketch
end BGT.Gap.Power.Rotations
