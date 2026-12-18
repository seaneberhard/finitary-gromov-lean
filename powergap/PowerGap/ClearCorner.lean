/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LineKernel

/-! With the field-line entries removed, the pair tests bound every column of the complementary corner. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {A B J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {V W U : Rot E}
  {H T : Submodule ℝ (E ⊗[ℝ] E)} {r s δ ε : ℝ}
  {L l k t e j : ℕ}

theorem free_column (a : ScalarList J K) (p : 0 ≤ r) (h : OnPairs J K Q (mat X) r)
    (d : X ∈ (lineTest J K (forbidden J K Q))ᗮ)
    (i : Fin (finrank ℝ (forbidden J K Q)ᗮ)) :
    ‖(forbidden J K Q)ᗮ.starProjection (mat X (freeBasis (forbidden J K Q) i))‖ ≤ r := by
  let P := forbidden J K Q
  let x := freeBasis P i
  have u : x ∈ Pᗮ := ((stdOrthonormalBasis ℝ Pᗮ) i).prop
  have n : ‖x‖ = 1 := (stdOrthonormalBasis ℝ Pᗮ).orthonormal.norm_eq_one i
  refine unit_detect (P := Pᗮ ⊓ (fieldLine J K x)ᗮ) p
    ⟨Pᗮ.starProjection_apply_mem _,lineTest_perp d i⟩ ?_
  intro y v w
  rw [inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr v.1]
  exact h x y ⟨n,w,field_free a u,field_free a v.1,perp_symmetry (field_orthogonal a v.2)⟩

theorem free_operator (a : ScalarList J K) (p : 0 ≤ r) (h : OnPairs J K Q (mat X) r)
    (v : X ∈ (lineTest J K (forbidden J K Q))ᗮ) :
    ‖mat (tensorBoth (forbidden J K Q)ᗮ.starProjection X)‖ ≤ dR E*r := by
  let P := forbidden J K Q
  have b : dR Pᗮ ≤ dR E := Nat.cast_le.mpr Pᗮ.finrank_le
  apply opNorm_le_bound _ (mul_nonneg (dR_nonneg E) p)
  intro x
  rw [mat_corner]
  refine (column_image (A := Pᗮ.starProjection * mat X)
    (Pᗮ.starProjection_apply_mem x) p (free_column a p h v)).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right b p) (Pᗮ.norm_starProjection_apply_le _)
    (norm_nonneg _) (mul_nonneg (dR_nonneg E) p)

variable [Nontrivial E]

theorem unscale_tensor (X : E ⊗[ℝ] E) : ‖X‖ ≤ dR E * ‖mat X‖ := by
  have u := vec_bound (mat X)
  rw [vec_mat] at u
  have e := dR_one (E := E)
  have p : dR E ≤ dR E ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (dR_nonneg E) e
  have z : ‖X‖^2 ≤ (dR E*‖mat X‖)^2 := by
    rw [mul_pow]
    exact u.trans (mul_le_mul_of_nonneg_right p (sq_nonneg _))
  exact le_of_sq_le_sq z (mul_nonneg (dR_nonneg E) (norm_nonneg _))

theorem corner_thin (a : ScalarList J K) (p : 0 ≤ r) (h : OnPairs J K Q (mat X) r)
    (v : X ∈ (lineTest J K (forbidden J K Q))ᗮ) :
    ‖tensorBoth (forbidden J K Q)ᗮ.starProjection X‖ ≤ dR E^2*r := by
  rw [sq,mul_assoc]
  exact (unscale_tensor _).trans (mul_le_mul_of_nonneg_left
    (free_operator a p h v) (dR_nonneg E))

end Sketch
end BGT.Gap.Power.Rotations
