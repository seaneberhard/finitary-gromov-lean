/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceLie

/-! The cubic remainder in a paired commutator entry is proportional to the square of the column error. -/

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

variable {u v : ℂ} {q : ℝ}

theorem CornerEntry.times_inverse (s : ScalarList J K)
    (f : CornerEntry (forbidden J K Q)ᗮ A q) (pq : 0 ≤ q)
    (a : SliceNorm (forbidden J K Q)ᗮ (adjoint A) r)
    (b : SliceFit (forbidden J K Q)ᗮ J U u h w) :
    CornerEntry (forbidden J K Q)ᗮ (A*offset U⁻¹) (r*w+q*h) := by
  have i := b.inverse s
  exact f.right pq a i.action i.norm (scale_stable s Q _)

theorem SliceFit.cubic (s : ScalarList J K) (l : h ≤ 1)
    (a : SliceFit (forbidden J K Q)ᗮ J U u h w)
    (b : SliceFit (forbidden J K Q)ᗮ J V v h w) :
    CornerEntry (forbidden J K Q)ᗮ
      (offset (U*V*U⁻¹*V⁻¹)-lieDelta (offset U) (offset V)) (18*h*w^2) := by
  let D := lieDelta (offset U) (offset V)
  have e : CornerEntry (forbidden J K Q)ᗮ D (2*w^2) := a.lie_corner s b
  have f := a.lie_star s b
  have i : CornerEntry (forbidden J K Q)ᗮ (D*offset U⁻¹) (6*h*w^2) :=
    (e.times_inverse s (by positivity) f a).mono (by ring_nf; exact le_rfl)
  have m : CornerEntry (forbidden J K Q)ᗮ (D*op U⁻¹) (8*w^2) := by
    have k := i.add e
    rw [offset,mul_sub,mul_one,sub_add_cancel] at k
    exact k.mono (by linarith only [mul_le_mul_of_nonneg_right l (sq_nonneg w)])
  have j : SliceNorm (forbidden J K Q)ᗮ (adjoint (D*op U⁻¹)) (4*h*w) := by
    rw [transpose_mul,reverse_adj,inv_inv]
    simpa only [one_mul] using f.mul (norm_op U)
  have t := m.times_inverse s (by positivity) j b
  have k := (t.add i).mono (show 4*h*w*w+8*w^2*h+6*h*w^2 ≤ 18*h*w^2 by
    ring_nf; exact le_rfl)
  have z : offset (U*V*U⁻¹*V⁻¹)-D = D*op U⁻¹*offset V⁻¹+D*offset U⁻¹ := by
    change op (U*V*U⁻¹*V⁻¹)-1-D = _
    rw [shifted_commutator]
    change D*op U⁻¹*op V⁻¹-D = _
    rw [offset,offset,mul_sub,mul_sub,mul_one,mul_one,sub_add_sub_cancel]
  rw [z]
  exact k

end Sketch
end BGT.Gap.Power.Rotations
