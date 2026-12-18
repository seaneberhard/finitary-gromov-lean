/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CornerProjection
public import PowerGap.AlmostFixedCount

/-! Read the singular projection on a subspace of the orthogonal complement. -/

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

variable {D : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E)}

theorem edge_defect (low : ‖edges P * D * Hᗮ.starProjection‖ ≤ 1/2)
    (inside : H ≤ T) (z : X ∈ Tᗮ) :
    ‖edges P (D X)‖ ≤ ‖X‖ / 2 := by
  have v := ((edges P * D * Hᗮ.starProjection).le_opNorm X).trans
    (mul_le_mul_of_nonneg_right low (norm_nonneg _))
  change ‖edges P (D (Hᗮ.starProjection X))‖ ≤ _ at v
  rw [starProjection_eq_self_iff.mpr (orthogonal_le inside z)] at v
  exact v.trans_eq (by ring)

theorem edge_move (bound : ‖D‖ ≤ 1) (cost : ‖D X-X‖ ≤ 2*ε)
    (small : ‖T.starProjection X‖ ≤ s+s) :
    ‖Tᗮ.starProjection X - D (Tᗮ.starProjection X)‖ ≤ 2*ε+4*s := by
  rw [starProjection_orthogonal_val,map_sub,sub_sub_sub_comm]
  have b : ‖D (T.starProjection X)‖ ≤ s+s :=
    ((D.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) bound)).trans small
  rw [norm_sub_rev] at cost
  exact (norm_sub_le _ _).trans
    ((add_le_add cost ((norm_sub_le _ _).trans (add_le_add small b))).trans_eq (by ring))

theorem edge_read (bound : ‖D‖ ≤ 1) (cost : ‖D X-X‖ ≤ 2*ε)
    (low : ‖edges P * D * Hᗮ.starProjection‖ ≤ 1/2)
    (inside : H ≤ T) (small : ‖T.starProjection X‖ ≤ s+s) :
    ‖edges P (Tᗮ.starProjection X)‖ ≤ ‖X‖/2 + (2*ε+4*s) := by
  let z := Tᗮ.starProjection X
  have a := (edge_defect low inside (Tᗮ.starProjection_apply_mem X)).trans
    (div_le_div_of_nonneg_right (Tᗮ.norm_starProjection_apply_le _) (by norm_num))
  have b := (edge_contract P _).trans (edge_move bound cost small)
  rw [map_sub] at b
  exact (norm_le_norm_add_norm_sub (edges P (D z)) (edges P z)).trans (by
    rw [norm_sub_rev]; exact add_le_add a b)

end Sketch
end BGT.Gap.Power.Rotations
