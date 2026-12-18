/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SingletonBound

/-! The row action of the stacked coefficients is the positive mixed covariance minus the output covariance acting on the first slot. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ F)
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {x y : F} {H : F → E}

open TensorProduct ContinuousLinearMap

variable {f : F → F} {a b r : ℝ} {D : F ⊗[ℝ] F}

theorem row_pure (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (j i : I) (y : F) :
    adjoint (bundle e f j) (y ⊗ₜ[ℝ] e i) =
      mat (mat (mixed f) (y ⊗ₜ[ℝ] e i)) (e j) -
        mat (moment f) (mat (y ⊗ₜ[ℝ] e i) (e j)) := by
  apply ext_inner_right ℝ
  intro x
  rw [adjoint_inner_left,real_inner_comm,bundle,bunch,stacked_entry,slices_entry e c b,
    inner_sub_left,mat_inner,mat_inner (mixed f),mat_inner (moment f),
    mixed,moment,inner_avg (mixed_int c b),inner_avg (dyad_int c b),
    ← integral_sub ((mixed_int c b).inner_const _) ((dyad_int c b).inner_const _)]
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp only [centeredPair,twoCoord,dyad,tandem,inner_tmul,mat_pure,rankOne_apply,
    real_inner_smul_right,real_inner_comm (e i) g,real_inner_comm (e j) g]
  ring

theorem row_identity (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (j : I) (Y : F ⊗[ℝ] F) :
    adjoint (bundle e f j) Y = mat (mat (mixed f) Y) (e j) - mat (moment f) (mat Y (e j)) := by
  rw [← rebuild e Y]
  simp only [map_sum,_root_.sum_apply,row_pure e c b,sum_sub_distrib]

theorem row_bound (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (Y : F ⊗[ℝ] F) :
    (∑ j, ‖adjoint (bundle e f j) Y‖^2) ≤ (2*‖mat (mixed f)‖^2+2*‖moment f‖^2)*‖Y‖^2 := by
  have l (j : I) : ‖adjoint (bundle e f j) Y‖^2 ≤
      2*‖mat (mat (mixed f) Y) (e j)‖^2+2*‖moment f‖^2*‖mat Y (e j)‖^2 := by
    rw [row_identity e c b]
    have p := ((mat (moment f)).le_opNorm (mat Y (e j))).trans
      (mul_le_mul_of_nonneg_right (mat_op _) (norm_nonneg _))
    refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add le_rfl p)) 2).trans ?_
    nlinarith only [sq_nonneg (‖mat (mat (mixed f) Y) (e j)‖-‖moment f‖*‖mat Y (e j)‖)]
  refine (sum_le_sum (fun i _ => l i)).trans ?_
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← pair_norm e,← pair_norm e,add_mul,
    mul_assoc (2:ℝ) (‖mat (mixed f)‖^2),← mul_pow]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    ((mat (mixed f)).le_opNorm _) _) (by norm_num)) le_rfl

end Sketch
end BGT.Gap.Power.Rotations
