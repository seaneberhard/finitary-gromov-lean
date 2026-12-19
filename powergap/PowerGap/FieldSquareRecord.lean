/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ColumnRecord

/-! Record the exceptional square and at most four coordinates from each good column. -/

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

abbrev SquareRecord (J K : E →L[ℝ] E) (P : Submodule ℝ E) :=
  (Fin (finrank ℝ P) → P) × ((i : Fin (finrank ℝ Pᗮ)) →
    fieldLine J K ((stdOrthonormalBasis ℝ Pᗮ) i))

def squareRecord (J K : E →L[ℝ] E) (P : Submodule ℝ E) (A : E →L[ℝ] E) :
    SquareRecord J K P :=
  (fun i => P.orthogonalProjectionOnto (A ((stdOrthonormalBasis ℝ P) i)),fun i =>
    (fieldLine J K ((stdOrthonormalBasis ℝ Pᗮ) i)).orthogonalProjectionOnto
      (A ((stdOrthonormalBasis ℝ Pᗮ) i)))

theorem square_record_sub (J K : E →L[ℝ] E) (P : Submodule ℝ E) (A B : E →L[ℝ] E) :
    squareRecord J K P (A-B) = squareRecord J K P A - squareRecord J K P B := by
  apply Prod.ext
  · funext i
    exact map_sub P.orthogonalProjectionOnto _ _
  funext i
  exact map_sub (fieldLine J K ((stdOrthonormalBasis ℝ Pᗮ) i)).orthogonalProjectionOnto _ _

theorem square_record_small (J K : E →L[ℝ] E) (P : Submodule ℝ E) (U : Rot E) :
    ‖squareRecord J K P (op U)‖ ≤ 1 := by
  have h (T W : Submodule ℝ E) (i : Fin (finrank ℝ W)) :
      ‖T.orthogonalProjectionOnto (op U ((stdOrthonormalBasis ℝ W) i))‖ ≤ 1 := by
    apply (T.orthogonalProjectionOnto.le_opNorm (U ((stdOrthonormalBasis ℝ W) i))).trans
    rw [U.norm_map,norm_coe,(stdOrthonormalBasis ℝ W).orthonormal.norm_eq_one,mul_one]
    exact T.orthogonalProjectionOnto_norm_le
  rw [Prod.norm_def]
  exact max_le ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (h P P))
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => h _ Pᗮ i))

theorem square_record_rank (J K : E →L[ℝ] E) (P : Submodule ℝ E) :
    finrank ℝ (SquareRecord J K P) ≤ (finrank ℝ P)^2 + 4*finrank ℝ E := by
  unfold SquareRecord
  rw [finrank_prod,finrank_pi_fintype,finrank_pi_fintype]
  refine (Nat.add_le_add le_rfl (sum_le_sum fun i _ => line_rank_le J K
    ((stdOrthonormalBasis ℝ Pᗮ) i))).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sq]
  rw [mul_comm (finrank ℝ Pᗮ)]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ Pᗮ.finrank_le)

end Sketch
end BGT.Gap.Power.Rotations
