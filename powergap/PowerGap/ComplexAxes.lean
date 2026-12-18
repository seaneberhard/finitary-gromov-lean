/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OpeningWord

/-! Coordinates in a complex eigendirection and its orthogonal partner. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}

theorem orthogonal (j : Imaginary J) (x : E) : ⟪J x,x⟫ = 0 := by
  have h := adjoint_inner_left J x x
  rw [j.skew,neg_apply,inner_neg_left,real_inner_comm (J x)] at h
  linarith

theorem first_axis (j : Imaginary J) (u : ‖x‖ = 1) (z : ℂ) :
    ⟪scaleMatrix J z x,x⟫ = z.re := by
  rw [scaleMatrix,add_apply,smul_apply,smul_apply,one_apply_eq_self,
    inner_add_left,real_inner_smul_left,real_inner_smul_left,orthogonal j,real_inner_self_eq_norm_sq,u]
  ring

theorem second_axis (j : Imaginary J) (u : ‖x‖ = 1) (z : ℂ) :
    ⟪scaleMatrix J z x,J x⟫ = z.im := by
  have d : ⟪J x,J x⟫ = 1 := by
    rw [← adjoint_inner_left]
    change ⟪(adjoint J*J) x,x⟫ = _
    rw [j.gram,one_apply_eq_self,real_inner_self_eq_norm_sq,u,one_pow]
  rw [scaleMatrix,add_apply,smul_apply,smul_apply,one_apply_eq_self,
    inner_add_left,real_inner_smul_left,real_inner_smul_left,d,real_inner_comm (J x),orthogonal j]
  ring

theorem complex_unit (j : Imaginary J) (u : ‖x‖ = 1) (e : op V x = scaleMatrix J z x) :
    ‖z‖ = 1 := by
  have d : ⟪scaleMatrix J z x,scaleMatrix J z x⟫ = 1 := by
    rw [← e,real_inner_self_eq_norm_sq,op_apply,V.norm_map,u,one_pow]
  have h : scaleMatrix J z x = z.re • x + z.im • J x := by
    rw [scaleMatrix,add_apply,smul_apply,smul_apply,one_apply_eq_self]
  conv_lhs at d => rhs; rw [h]
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
    first_axis j u,second_axis j u] at d
  have e2 : ‖z‖^2 = 1 := by rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,d]
  nlinarith only [e2,norm_nonneg z]

theorem complex_power (s : ScalarList J K) (nj : J ≠ 0) (a : Commute J (op V))
    (e : op V x = scaleMatrix J z x) (l : ℕ) :
    op (V^l) x = scaleMatrix J (z^l) x := by
  rw [map_pow,scale_nat s (fun h => (nj h).elim)]
  induction l with
  | zero => rw [pow_zero,pow_zero]
  | succ l ih =>
    rw [pow_succ',pow_succ,mul_apply_eq_comp,ih]
    change (op V * scaleMatrix J z ^ l) x = _
    rw [((scale_central a z).symm.pow_right l).eq,
      mul_apply_eq_comp,mul_apply_eq_comp,e]

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
