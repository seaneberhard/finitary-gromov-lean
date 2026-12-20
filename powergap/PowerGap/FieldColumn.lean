/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CrossGrid

/-! For a fixed real unit column, only its own field line and the exceptional space have to be recorded. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J K A : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E}

variable [FiniteDimensional ℝ E]

variable {X Y : E ⊗[ℝ] E} {r s : ℝ}

omit [FiniteDimensional ℝ E] in
theorem unit_detect {w : E} (p : 0 ≤ r) (m : w ∈ P)
    (h : ∀ y ∈ P, ‖y‖ = 1 → |⟪w,y⟫| ≤ r) : ‖w‖ ≤ r := by
  by_cases z : w = 0
  · rwa [z,norm_zero]
  have d := norm_pos_iff.mpr z
  have y : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr d.le),inv_mul_cancel₀ d.ne']
  have b := h _ (P.smul_mem _ m) y
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ d.ne',
    abs_of_pos d] at b
  exact b

def OnPairs (J K : E →L[ℝ] E) (Q : Submodule ℝ E) (A : E →L[ℝ] E) (r : ℝ) :=
  ∀ x y, LinePair J K Q x y → |⟪A x,y⟫| ≤ r

theorem OnPairs.column (p : 0 ≤ r) (h : OnPairs J K Q A r) (s : ScalarList J K)
    (a : x ∈ (forbidden J K Q)ᗮ) (n : ‖x‖ = 1) :
    ‖A x‖ ≤ ‖(forbidden J K Q ⊔ fieldLine J K x : Submodule ℝ E).starProjection (A x)‖ + r := by
  let B := forbidden J K Q
  let L := fieldLine J K x
  let S := B ⊔ L
  have m : ‖Sᗮ.starProjection (A x)‖ ≤ r := by
    refine unit_detect p (Sᗮ.starProjection_apply_mem _) ?_
    intro y v w
    have u : y ∈ Bᗮ := orthogonal_le (show B ≤ S from le_sup_left) v
    have b : y ∈ Lᗮ := orthogonal_le (show L ≤ S from le_sup_right) v
    rw [inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr v]
    exact h x y ⟨n,w,field_free s a,field_free s u,perp_symmetry (field_orthogonal s b)⟩
  have e := (norm_add_le (S.starProjection (A x)) (Sᗮ.starProjection (A x))).trans
    (add_le_add le_rfl m)
  rw [starProjection_add_starProjection_orthogonal] at e
  exact e

omit [FiniteDimensional ℝ E] in
theorem OnPairs.perturb {B : E →L[ℝ] E}
    (a : OnPairs J K Q A r) (b : ‖B-A‖ ≤ s) :
    OnPairs J K Q B (r+s) := by
  intro x y h
  have v : |⟪(B-A) x,y⟫| ≤ s :=
    (inner_estimate _ h.right.le).trans (((B-A).le_opNorm _).trans
      (by rw [h.left,mul_one]; exact b))
  rw [sub_apply,inner_sub_left] at v
  exact (abs_sub_abs_le_abs_sub _ _).trans v |> fun d => by linarith only [d,a x y h]

omit [FiniteDimensional ℝ E] in
theorem relative_norm (U V : Rot E) : ‖offset (U⁻¹*V)‖ = ‖op V-op U‖ := by
  have e : offset (U⁻¹*V) = op (U⁻¹*V) - op (U⁻¹*U) := by
    rw [offset,inv_mul_cancel,map_one]
  rw [e]
  exact le_antisymm (by
    simpa only [mul_inv_cancel_left] using rot_shift_le U (U⁻¹*V) (U⁻¹*U))
    (rot_shift_le U⁻¹ V U)

omit [FiniteDimensional ℝ E] in
theorem OnPairs.unbase (a : OnPairs J K Q (offset (U⁻¹*V)) (r * ‖offset (U⁻¹*V)‖))
    (v : ‖offset U‖ ≤ r) :
    OnPairs J K Q (op V-op U) (2*r*‖op V-op U‖) := by
  rw [← relative_norm,two_mul,add_mul]
  refine a.perturb ?_
  have e : op V - op U - offset (U⁻¹*V) = offset U * offset (U⁻¹*V) := by
    rw [offset,offset,sub_mul,one_mul,mul_sub,mul_one,← map_mul,mul_inv_cancel_left]
  rw [e]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right v (norm_nonneg _))

end Sketch
end BGT.Gap.Power.Rotations
