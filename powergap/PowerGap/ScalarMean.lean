/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TwistAverage
public import PowerGap.TwistUnitary
public import PowerGap.CosineOperator

/-! Averaging a nearly scalar orbit yields one approximate scalar at scale two over the orbit length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

theorem twist_residual (c : X*adjoint X = 1) (le : ‖X‖ ≤ 1) (V : Rot E) (H : ℕ) :
    ‖(op V-X)*twistAverage (adjoint X*op V) H‖ ≤ 2/H := by
  have l : ‖adjoint X*op V‖ ≤ 1 := by
    apply (norm_mul_le _ _).trans
    rw [adjoint.norm_map]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_op _)).trans le
  have r : op V-X = X*(adjoint X*op V-1) := by
    rw [mul_sub,← mul_assoc,c,one_mul,mul_one]
  rw [r,mul_assoc]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) le).trans
    (twist_error _ H l))

theorem inverse_residual (c : Commute X (op V)) (e : adjoint X*X = 1)
    (le : ‖X‖ ≤ 1) (Y : E →L[ℝ] E) :
    ‖(op V⁻¹-adjoint X)*Y‖ ≤ ‖(op V-X)*Y‖ := by
  have i : op V⁻¹*X = X*op V⁻¹ := by
    calc
      _ = op V⁻¹*(X*op V)*op V⁻¹ := by
        rw [mul_assoc,mul_assoc,← map_mul op,mul_inv_cancel,map_one,mul_one]
      _ = _ := by rw [c.eq,← mul_assoc,← map_mul op,inv_mul_cancel,map_one,one_mul]
  have k : op V⁻¹-adjoint X = -(adjoint X*op V⁻¹)*(op V-X) := by
    rw [neg_mul,mul_sub,mul_assoc,mul_assoc,← map_mul op,inv_mul_cancel,map_one,mul_one,
      i,← mul_assoc,e,one_mul,neg_sub]
  rw [k,mul_assoc,neg_mul,norm_neg]
  refine (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  refine (norm_mul_le _ _).trans ?_
  rw [adjoint.norm_map]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_op _)).trans le

theorem cosine_residual (s : ScalarList J K) (c : Commute J (op V))
    (a : J = 0 → u.im = 0) (b : ‖u‖ = 1) (Y : E →L[ℝ] E) :
    ‖(cosOp V-u.re • (1:E →L[ℝ] E))*Y‖ ≤ ‖(op V-scaleMatrix J u)*Y‖ := by
  let X := scaleMatrix J u
  have q := inverse_residual (scale_central c u) (scale_unit s a b).1
    ((scale_bound (scalar_cases s).1 _).trans_eq b) Y
  have g : cosOp V - u.re • (1:E →L[ℝ] E) =
      (2:ℝ)⁻¹ • ((op V-X)+(op V⁻¹-adjoint X)) := by
    rw [cosOp,sub_add_sub_comm,scale_symmetric s u]
    module
  rw [g,smul_mul_assoc,add_mul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  have t := norm_add_le ((op V-X)*Y) ((op V⁻¹-adjoint X)*Y)
  dsimp [X] at t ⊢
  linarith only [t,q]

end Sketch
end BGT.Gap.Power.Rotations
