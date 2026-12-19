/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PulseControl
public import PowerGap.ColumnControl

/-! Transfer good columns to both the difference and its adjoint and bound the missing corner. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {P Q : Submodule ℝ E} {r s : ℝ}

theorem field_free_full (a : ScalarList J K) (h : x ∈ (forbidden J K Q)ᗮ) :
    fieldLine J K x ≤ (forbidden J K Q)ᗮ := by
  have u := perp_symmetry (field_free a h)
  have w (y) (hy : y ∈ Q) := fieldLine_le.mp (field_orthogonal a (u hy))
  refine perp_symmetry (sup_le (sup_le u ?_) (sup_le ?_ ?_))
  · rintro _ ⟨y,hy,rfl⟩
    exact (w y hy).2.1
  · rintro _ ⟨y,hy,rfl⟩
    exact (w y hy).2.2.1
  · rintro _ ⟨y,hy,rfl⟩
    exact (w y hy).2.2.2

theorem GoodColumns.perturb (v : GoodColumns J K Q A r) (b : ‖B-A‖ ≤ s) :
    GoodColumns J K Q B (r+s) := by
  intro x f n
  have i := add_le_add (v x f n) ((offLine_norm J K (B-A) n).trans b)
  unfold offLine at *
  have u := (norm_add_le _ _).trans i
  rw [← map_add,sub_apply,add_sub_cancel] at u
  exact u

theorem GoodColumns.unbase (a : GoodColumns J K Q (offset (U⁻¹*V)) (r * ‖offset (U⁻¹*V)‖))
    (u : ‖offset U‖ ≤ r) (v : ‖offset V‖ ≤ r) :
    GoodColumns J K Q (op V-op U) (2*r*‖op V-op U‖) ∧
    GoodColumns J K Q (adjoint (op V-op U)) (2*r*‖op V-op U‖) := by
  rw [← relative_norm,two_mul,add_mul]
  have e : op V - op U - offset (U⁻¹*V) = offset U * offset (U⁻¹*V) := by
    rw [offset,offset,sub_mul,one_mul,mul_sub,mul_one,← map_mul,mul_inv_cancel_left]
  have q : ‖adjoint (op V-op U) + offset (U⁻¹*V)‖ ≤ r*‖offset (U⁻¹*V)‖ := by
    have f : adjoint (op V-op U) + offset (U⁻¹*V) =
        offset (U⁻¹*V) * (1-op V⁻¹) := by
      rw [map_sub,reverse_adj,reverse_adj,offset,mul_sub,mul_one,sub_mul,one_mul,← map_mul,
        mul_inv_cancel_right]
      abel
    rw [f]
    refine (norm_mul_le _ _).trans ?_
    rw [norm_sub_rev,shift_inverse,mul_comm]
    exact mul_le_mul_of_nonneg_right v (norm_nonneg _)
  refine ⟨a.perturb (by
    rw [e]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right u (norm_nonneg _))),?_⟩
  have l : GoodColumns J K Q (-adjoint (op V-op U)) (r*‖offset (U⁻¹*V)‖+r*‖offset (U⁻¹*V)‖) := by
    apply a.perturb
    rwa [sub_eq_add_neg,← neg_add,norm_neg]
  intro x f n
  simpa only [offLine,neg_apply,map_neg,norm_neg] using l x f n

theorem GoodColumns.left (a : ScalarList J K) (p : 0 ≤ r)
    (g : GoodColumns J K Q (adjoint A) r) (h : z ∈ forbidden J K Q) (w : ‖z‖ = 1) :
    ‖(forbidden J K Q)ᗮ.starProjection (A z)‖ ≤ r := by
  let P := forbidden J K Q
  refine unit_detect p (Pᗮ.starProjection_apply_mem _) ?_
  intro x hx n
  have u := inner_estimate (offLine J K (adjoint A) x) w.le
  rw [inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr hx,
    ← adjoint_inner_right,real_inner_comm]
  have l := u.trans (g x (field_free a hx) n)
  have k := perp_symmetry (field_free_full a hx) h
  rwa [offLine,inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr k] at l

end Sketch
end BGT.Gap.Power.Rotations
