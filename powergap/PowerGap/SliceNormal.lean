/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceComplex
public import PowerGap.SineOperator

/-! The discrepancy between a rotation and a commuting scalar is normal. -/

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

variable {u v : ℂ}

theorem offset_normal (Y : Rot E) :
    adjoint (offset Y)*offset Y = offset Y*adjoint (offset Y) := by
  rw [offset,map_sub,adjoint_one,reverse_adj,sub_mul,sub_mul,mul_sub,
    mul_sub (op Y),one_mul,one_mul,mul_one,mul_one,← map_mul,← map_mul,
    inv_mul_cancel,mul_inv_cancel,map_one]
  abel

omit [FiniteDimensional ℝ E] in
theorem offset_comm (c : Commute J (op Y)) : J*offset Y = offset Y*J := by
  rw [offset,mul_sub,sub_mul,c.eq,mul_one,one_mul]

theorem offset_adjoint (Y : Rot E) : adjoint (offset Y) = offset Y⁻¹ := by
  rw [offset,offset,map_sub,adjoint_one,reverse_adj]

theorem scalar_normal (s : ScalarList J K) (c : Commute J (op Y)) (u : ℂ) :
    adjoint (offset Y-scaleMatrix J u)*(offset Y-scaleMatrix J u) =
      (offset Y-scaleMatrix J u)*adjoint (offset Y-scaleMatrix J u) := by
  have a : J*adjoint (offset Y) = adjoint (offset Y)*J := by
    rw [offset_adjoint]
    exact offset_comm (Spectrum.comm_inv c)
  rw [map_sub,sub_mul,sub_mul,mul_sub,mul_sub (scaleMatrix J u),
    mul_sub (offset Y),mul_sub (adjoint (scaleMatrix J u)),offset_normal,
    scale_adj (field_skew s).1,scale_comm (offset_comm c),scale_comm a,
    scale_comm (scale_j J u)]
  abel

structure SliceFit (P : Submodule ℝ E) (J : E →L[ℝ] E) (Y : Rot E)
    (u : ℂ) (h w : ℝ) : Prop where
  centre : Commute J (op Y)
  bound : ‖offset Y‖ ≤ h
  norm : ‖scaleMatrix J u‖ ≤ h
  action : SliceNorm P (offset Y-scaleMatrix J u) w

theorem GoodColumns.fit_rotation (g : GoodColumns J K Q (offset Y) w) (s : ScalarList J K)
    (p : 0 ≤ w) (dim : 4*finrank ℝ Q+8 < finrank ℝ E) (n : ‖offset Y‖ ≤ h)
    (c : Commute J (op Y)) :
    ∃ u : ℂ, SliceFit (forbidden J K Q)ᗮ J Y u h (13*w) := by
  obtain ⟨u,k,e⟩ := g.complex_fit s p dim (offset_comm c)
  exact ⟨u,c,n,k.trans n,e⟩

theorem SliceFit.inverse (s : ScalarList J K) (f : SliceFit P J Y u h w) :
    SliceFit P J Y⁻¹ (conj u) h w := by
  have n := f.action.flip (scalar_normal s f.centre u)
  rw [map_sub,offset_adjoint,scale_adj (field_skew s).1] at n
  refine ⟨Spectrum.comm_inv f.centre,(shift_inverse _).le.trans f.bound,?_,n⟩
  rw [← scale_adj (field_skew s).1,adjoint.norm_map]
  exact f.norm

end Sketch
end BGT.Gap.Power.Rotations
