/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FieldColumn

/-! A record of the exceptional columns and the short list of coordinates required on each remaining column. -/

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

variable {r s : ℝ} {B : E →L[ℝ] E}

def columnSpace (J K : E →L[ℝ] E) (P : Submodule ℝ E) (i : Fin (finrank ℝ Pᗮ)) :=
  P ⊔ fieldLine J K ((stdOrthonormalBasis ℝ Pᗮ) i)

abbrev ColumnRecord (J K : E →L[ℝ] E) (P : Submodule ℝ E) :=
  (Fin (finrank ℝ P) → E) × ((i : Fin (finrank ℝ Pᗮ)) → columnSpace J K P i)

def columnRecord (J K : E →L[ℝ] E) (P : Submodule ℝ E) (A : E →L[ℝ] E) :
    ColumnRecord J K P :=
  (fun i => A ((stdOrthonormalBasis ℝ P) i),fun i =>
    (columnSpace J K P i).orthogonalProjectionOnto (A ((stdOrthonormalBasis ℝ Pᗮ) i)))

theorem record_difference (J K : E →L[ℝ] E) (P : Submodule ℝ E) (A B : E →L[ℝ] E) :
    columnRecord J K P (A-B) = columnRecord J K P A - columnRecord J K P B := by
  apply Prod.ext
  · rfl
  funext i
  exact map_sub (columnSpace J K P i).orthogonalProjectionOnto _ _

theorem record_small (J K : E →L[ℝ] E) (P : Submodule ℝ E) (U : Rot E) :
    ‖columnRecord J K P (op U)‖ ≤ 1 := by
  rw [Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    exact (U.norm_map _).le.trans ((stdOrthonormalBasis ℝ P).orthonormal.norm_eq_one i).le
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  apply ((columnSpace J K P i).orthogonalProjectionOnto.le_opNorm
    (U ((stdOrthonormalBasis ℝ Pᗮ) i))).trans
  rw [U.norm_map,norm_coe,(stdOrthonormalBasis ℝ Pᗮ).orthonormal.norm_eq_one,mul_one]
  exact (columnSpace J K P i).orthogonalProjectionOnto_norm_le

theorem column_rank (J K : E →L[ℝ] E) (P : Submodule ℝ E) :
    finrank ℝ (ColumnRecord J K P) ≤ (2*finrank ℝ P + 4)*finrank ℝ E := by
  have a (i) : finrank ℝ (columnSpace J K P i) ≤ finrank ℝ P+4 :=
    (add_rank_bound _ _).trans (Nat.add_le_add le_rfl (line_rank_le _ _ _))
  unfold ColumnRecord
  rw [finrank_prod,finrank_pi_fintype,finrank_pi_fintype]
  apply (Nat.add_le_add le_rfl (sum_le_sum fun i _ => a i)).trans
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  have d : finrank ℝ Pᗮ ≤ finrank ℝ E := Pᗮ.finrank_le
  apply (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ d)).trans
  exact le_of_eq (by ring)

theorem column_image {w : E} (h : w ∈ P) (p : 0 ≤ r)
    (c : ∀ i, ‖A ((stdOrthonormalBasis ℝ P) i)‖ ≤ r) :
    ‖A w‖ ≤ dR P * r * ‖w‖ := by
  let b := stdOrthonormalBasis ℝ P
  let v : P := ⟨w,h⟩
  have m (i) : ‖⟪b i,v⟫ • A (b i)‖ ≤ r*‖w‖ := by
    rw [norm_smul,mul_comm]
    apply mul_le_mul (c i) _ (norm_nonneg _) p
    exact (norm_inner_le_norm (𝕜 := ℝ) (b i) v).trans_eq (by
      rw [b.orthonormal.norm_eq_one,one_mul]; rfl)
  have e : (∑ i, ⟪b i,v⟫ • A (b i)) = A w := by
    have t := congrArg (A.comp P.subtypeL) (b.sum_repr' v)
    simp only [map_sum,map_smul] at t
    exact t
  rw [← e]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => m i).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_assoc]
  rfl

end Sketch
end BGT.Gap.Power.Rotations
