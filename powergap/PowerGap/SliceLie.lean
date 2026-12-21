/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceEntries

/-! A commutator is small on the good subspace relative to the off-line displacement. -/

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

omit [FiniteDimensional ℝ E] in
theorem SliceFit.delta (a : SliceFit P J U u h w) :
    ‖offset U - scaleMatrix J u‖ ≤ 2*h := by
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add a.bound a.norm)

theorem SliceFit.star (s : ScalarList J K) (a : SliceFit P J U u h w) :
    SliceNorm P (adjoint (offset U-scaleMatrix J u)) w :=
  a.action.flip (scalar_normal s a.centre u)

omit [FiniteDimensional ℝ E] in
theorem SliceFit.lie (a : SliceFit P J U u h w) (b : SliceFit P J V v h w) :
    lieDelta (offset U) (offset V) =
      lieDelta (offset U-scaleMatrix J u) (offset V-scaleMatrix J v) := by
  rw [lieDelta,lieDelta,sub_mul (offset U),sub_mul (offset V),mul_sub,mul_sub,mul_sub,mul_sub,
    scale_comm (offset_comm b.centre),scale_comm (offset_comm a.centre),scale_comm (scale_j J v)]
  abel

theorem SliceFit.lie_star (s : ScalarList J K) (a : SliceFit P J U u h w)
    (b : SliceFit P J V v h w) :
    SliceNorm P (adjoint (lieDelta (offset U) (offset V))) (4*h*w) := by
  rw [a.lie b,lieDelta,map_sub,transpose_mul,transpose_mul]
  have c := (a.star s).mul ((adjoint.norm_map _).le.trans b.delta)
  have d := (b.star s).mul ((adjoint.norm_map _).le.trans a.delta)
  exact (c.sub d).mono (by ring_nf; exact le_rfl)

theorem SliceFit.lie_corner (s : ScalarList J K) (a : SliceFit P J U u h w)
    (b : SliceFit P J V v h w) :
    CornerEntry P (lieDelta (offset U) (offset V)) (2*w^2) := by
  rw [a.lie b,lieDelta,two_mul,sq]
  exact (CornerEntry.product (a.star s) b.action).sub (CornerEntry.product (b.star s) a.action)

theorem SliceFit.commutator (s : ScalarList J K) (a : SliceFit P J U u h w)
    (b : SliceFit P J V v h w) :
    SliceNorm P (adjoint (offset (U*V*U⁻¹*V⁻¹))) (4*h*w) ∧
      SliceNorm P (offset (U*V*U⁻¹*V⁻¹)) (4*h*w) := by
  have e : SliceNorm P (adjoint (offset (U*V*U⁻¹*V⁻¹))) (4*h*w) := by
    rw [offset,shifted_commutator,transpose_mul,transpose_mul,
      reverse_adj,reverse_adj,inv_inv,inv_inv]
    have i := ((a.lie_star s b).mul (norm_op U)).mul (norm_op V)
    rwa [one_mul,one_mul] at i
  have i := e.flip (by rw [adjoint_adjoint]; exact (offset_normal _).symm)
  rw [adjoint_adjoint] at i
  exact ⟨e,i⟩

end Sketch
end BGT.Gap.Power.Rotations
