/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CornerSquare
public import PowerGap.DiagonalOps

/-! Remove the corner orthogonal to the exceptional rows and columns. -/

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

def edges (P : Submodule ℝ E) : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E) :=
  1 - tensorBoth Pᗮ.starProjection

theorem edges_adj (P : Submodule ℝ E) : adjoint (edges P) = edges P := by
  rw [edges,map_sub,both_adj,proj_adj,adjoint_one]

theorem edges_sq (P : Submodule ℝ E) : edges P * edges P = edges P := by
  have a : Pᗮ.starProjection * Pᗮ.starProjection = Pᗮ.starProjection := by
    apply ContinuousLinearMap.ext
    intro x
    exact starProjection_eq_self_iff.mpr (Pᗮ.starProjection_apply_mem x)
  rw [edges,sub_mul,one_mul,mul_sub,mul_one,← both_mul,a,sub_self,sub_zero]

theorem contract_proj {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {D : F →L[ℝ] F}
    (sym : adjoint D = D) (sq : D * D = D) (x : F) : ‖D x‖ ≤ ‖x‖ := by
  by_cases z : D x = 0
  · rw [z,norm_zero]; exact norm_nonneg _
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr z)
  rw [← _root_.sq,← real_inner_self_eq_norm_sq,← adjoint_inner_right,sym]
  change ⟪x,(D*D) x⟫ ≤ _
  rw [sq]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

theorem edge_contract (P : Submodule ℝ E) (v : E ⊗[ℝ] E) :
    ‖edges P v‖ ≤ ‖v‖ :=
  contract_proj (edges_adj P) (edges_sq P) v

theorem corner_contract (P : Submodule ℝ E) (v : E ⊗[ℝ] E) :
    ‖tensorBoth P.starProjection v‖ ≤ ‖v‖ := by
  have a : P.starProjection * P.starProjection = P.starProjection := by
    apply ContinuousLinearMap.ext
    intro x
    exact starProjection_eq_self_iff.mpr (P.starProjection_apply_mem x)
  exact contract_proj (by rw [both_adj,proj_adj]) (by rw [← both_mul,a]) v

theorem mat_corner (P : Submodule ℝ E) (v : E ⊗[ℝ] E) (x : E) :
    mat (tensorBoth P.starProjection v) x = P.starProjection (mat v (P.starProjection x)) := by
  apply ext_inner_right ℝ
  intro y
  rw [mat_inner,← adjoint_inner_right,both_adj,proj_adj,both_pure,
    inner_starProjection_left_eq_right,mat_inner]

end Sketch
end BGT.Gap.Power.Rotations
