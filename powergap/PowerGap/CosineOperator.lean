/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PeakDecay
public import PowerGap.ScalarDeviation

/-! The eigenvalues of the symmetric part of a rotation evolve by the real Chebyshev recurrence. -/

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

def cosOp (U : Rot E) : E →L[ℝ] E := (2:ℝ)⁻¹ • (op U + op U⁻¹)

theorem cosOp_symm (U : Rot E) : (cosOp U).toLinearMap.IsSymmetric := by
  have e : adjoint (cosOp U) = cosOp U := by
    rw [cosOp,map_smulₛₗ,map_add,counit,counit,starRingEnd_apply,star_trivial]
    change (2:ℝ)⁻¹ • (op U⁻¹+op U⁻¹⁻¹) = _
    rw [inv_inv,add_comm]
  intro x y
  change ⟪cosOp U x,y⟫ = ⟪x,cosOp U y⟫
  rw [← adjoint_inner_left,e]

omit [FiniteDimensional ℝ E] in
theorem cosOp_contract (U : Rot E) : ‖cosOp U‖ ≤ 1 := by
  rw [cosOp,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2⁻¹)]
  have y := (norm_add_le (op U) (op U⁻¹)).trans (add_le_add (norm_op _) (norm_op _))
  linarith

omit [FiniteDimensional ℝ E] in
theorem cosOp_one : cosOp (1 : Rot E) = 1 := by
  rw [cosOp,inv_one,map_one]
  module

theorem cosOp_trace (U : Rot E) : tau (cosOp U) = tau (op U) := by
  have e : op U⁻¹ = adjoint (op U) := (counit U).symm
  rw [cosOp,e,map_smul,map_add,tau_adj,smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
theorem cosOp_rec (U : Rot E) (n : ℕ) :
    cosOp (U^(n+2)) = (2:ℝ) • (cosOp (U^(n+1))*cosOp U) - cosOp (U^n) := by
  have a : U^(n+1)*U⁻¹ = U^n := by rw [pow_succ,mul_inv_cancel_right]
  have d : (U^(n+1))⁻¹*U = (U^n)⁻¹ := by
    rw [pow_succ',mul_inv_rev,inv_mul_cancel_right]
  have e : (U^(n+1))⁻¹*U⁻¹ = (U^(n+2))⁻¹ := by
    rw [← mul_inv_rev,← pow_succ']
  unfold cosOp
  rw [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,mul_add,
    ← map_mul,← map_mul,← map_mul,← map_mul,a,d,e,← pow_succ]
  module

omit [FiniteDimensional ℝ E] in
theorem cosOp_eval (g : Diagonal b (cosOp U) z) (n : ℕ) (i : A) :
    cosOp (U^n) (b i) = turnCos n (z i) • b i := by
  induction n using Nat.twoStepInduction with
  | zero => rw [pow_zero,cosOp_one,turnCos,one_smul]; rfl
  | one => rw [pow_one,turnCos,g.eval]
  | more n u v =>
    rw [cosOp_rec,sub_apply,smul_apply]
    change (2:ℝ) • cosOp (U^(n+1)) (cosOp U (b i)) - _ = _
    rw [g.eval,map_smul,v,u,turnCos,smul_smul,smul_smul,sub_smul,mul_assoc]

omit [FiniteDimensional ℝ E] in
theorem cosOp_unit (g : Diagonal b (cosOp U) z) (i : A) : |z i| ≤ 1 := by
  have e := (cosOp U).le_of_opNorm_le (cosOp_contract U) (b i)
  rwa [g.eval,norm_smul,b.orthonormal.norm_eq_one,mul_one,mul_one,Real.norm_eq_abs] at e

end Sketch
end BGT.Gap.Power.Rotations
