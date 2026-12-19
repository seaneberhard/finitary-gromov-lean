/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CoreTrace
public import PowerGap.SquareRecord
public import PowerGap.SingularCut

/-! The same singular cutoff controls both sides of all pair differences. -/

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
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}


theorem core_cut (h : ‖vec (A-1)‖^2 ≤ 10*r) :
    ∃ P : Submodule ℝ E, finrank ℝ P ≤ 160*r ∧ ‖(A-1)*Pᗮ.starProjection‖ ≤ 1/4 := by
  apply small_singular (by norm_num)
  rw [← vec_square]
  push_cast
  exact h.trans_eq (by ring)

theorem core_right (p : ‖(A-1)*Pᗮ.starProjection‖ ≤ 1/4)
    (v : ‖(op V-1)*A‖ ≤ δ) (u : ‖(op U-1)*A‖ ≤ δ) :
    ‖(op V-op U)*Pᗮ.starProjection‖ ≤ 2*δ+‖op V-op U‖/4 := by
  let X := op V-op U
  have eq : X*A = (op V-1)*A-(op U-1)*A := by
    rw [← sub_mul,sub_sub_sub_cancel_right]
  have s : ‖X*A‖ ≤ 2*δ := by
    rw [eq,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add v u)
  have w : X*Pᗮ.starProjection = (X*A)*Pᗮ.starProjection-X*((A-1)*Pᗮ.starProjection) := by
    rw [← mul_assoc X (A-1),mul_sub,mul_one,sub_mul (X*A) X]
    abel
  change ‖X*Pᗮ.starProjection‖ ≤ _
  rw [w]
  apply (norm_sub_le _ _).trans
  refine add_le_add ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    Pᗮ.starProjection_norm_le).trans s)) ?_
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left p (norm_nonneg _)).trans_eq
    (by rw [← div_eq_mul_one_div]))

theorem core_compression (p : ‖(A-1)*Pᗮ.starProjection‖ ≤ 1/4)
    (v : ‖(op V-1)*A‖ ≤ δ) (u : ‖(op U-1)*A‖ ≤ δ)
    (v' : ‖(op V⁻¹-1)*A‖ ≤ δ) (u' : ‖(op U⁻¹-1)*A‖ ≤ δ)
    (rec : ‖compression P V-compression P U‖ ≤ δ) :
    ‖op V-op U‖ ≤ 10*δ := by
  let X := op V-op U
  have a := core_right p v u
  have b := core_right p v' u'
  rw [← adj_op_inv,← adj_op_inv,← map_sub,adjoint.norm_map,
    ← proj_adj Pᗮ,← transpose_mul,adjoint.norm_map] at b
  have eq : X = P.starProjection*X*P.starProjection +
      Pᗮ.starProjection*X*P.starProjection+X*Pᗮ.starProjection := by
    rw [show Pᗮ.starProjection = 1-P.starProjection from P.starProjection_orthogonal,
      sub_mul,one_mul,sub_mul,mul_sub X 1 _,mul_one]
    abel
  have g := (norm_mul_le (Pᗮ.starProjection*X) P.starProjection).trans
    ((mul_le_of_le_one_right (norm_nonneg _) P.starProjection_norm_le).trans b)
  have h : ‖X‖ ≤ (δ+(2*δ+‖op V-op U‖/4))+(2*δ+‖op V-op U‖/4) := by
    rw [eq]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (compression_projected rec) g)) a)
  unfold X at h
  linarith only [h]

end Sketch
end BGT.Gap.Power.Rotations
