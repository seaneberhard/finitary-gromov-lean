/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ColumnRecord

/-! Recover the operator norm from the exceptional columns and the short records, using the off-diagonal estimate for all other coordinates. -/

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

theorem column_op_norm (a : ScalarList J K) (p : 0 ≤ r) (h : OnPairs J K Q A r)
    (d : ‖columnRecord J K (forbidden J K Q) A‖ ≤ s) : ‖A‖ ≤ dR E * (s+r) := by
  let P := forbidden J K Q
  have b : 0 ≤ s := (norm_nonneg _).trans d
  have v := add_nonneg b p
  have left (i) : ‖A ((stdOrthonormalBasis ℝ P) i)‖ ≤ s+r :=
    (pi_norm_le_iff_of_nonneg b |>.mp ((norm_fst_le _).trans d) i).trans (le_add_of_nonneg_right p)
  have right (i) : ‖A ((stdOrthonormalBasis ℝ Pᗮ) i)‖ ≤ s+r := by
    let e := stdOrthonormalBasis ℝ Pᗮ
    have m := (pi_norm_le_iff_of_nonneg b).mp ((norm_snd_le _).trans d) i
    exact (h.column p a (e i).prop (e.orthonormal.norm_eq_one i)).trans (add_le_add m le_rfl)
  apply opNorm_le_bound _ (mul_nonneg (dR_nonneg E) v)
  intro z
  have f (S : Submodule ℝ E)
      (c : ∀ i, ‖A ((stdOrthonormalBasis ℝ S) i)‖ ≤ s+r) :
      ‖A (S.starProjection z)‖ ≤ dR S * (s+r) * ‖z‖ := by
    refine (column_image (S.starProjection_apply_mem z) v c).trans
      (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (dR_nonneg _) v))
    exact (S.starProjection.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) S.starProjection_norm_le)
  have k := (norm_add_le _ _).trans (add_le_add (f P left) (f Pᗮ right))
  rw [← map_add,starProjection_add_starProjection_orthogonal,← add_mul,← add_mul,
    dR,dR,← Nat.cast_add,finrank_add_finrank_orthogonal] at k
  exact k

theorem column_separate (a : ScalarList J K) (p : 0 ≤ r)
    (small : 4*dR E*r ≤ 1) (h : OnPairs J K Q (A-B) (2*r*‖A-B‖))
    (large : 4*dR E*s < ‖A-B‖) :
    s+s ≤ ‖columnRecord J K (forbidden J K Q) A - columnRecord J K (forbidden J K Q) B‖ := by
  rw [← record_difference]
  by_contra! e
  have b := column_op_norm a (by positivity) h e.le
  linarith only [b,large,mul_le_mul_of_nonneg_right small (norm_nonneg (A-B))]

theorem count_local (a : ScalarList J K) {F : Finset (Rot E)} {l : ℕ}
    (p : 0 ≤ r) (small : 4*dR E*r ≤ 1) (e : 0 < s) (fit : 1+s ≤ 2^l*s)
    (near : ∀ U ∈ F, ‖offset U‖ ≤ r)
    (large : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → 4*dR E*s < ‖op U - op V‖)
    (pair : ∀ U ∈ F, ∀ V ∈ F, U ≠ V →
      OnPairs J K Q (offset (U⁻¹*V)) (r*‖offset (U⁻¹*V)‖)) :
    F.card ≤ 2^(l*((8*finrank ℝ Q+4)*finrank ℝ E)) := by
  let P := forbidden J K Q
  let f := fun U : Rot E => columnRecord J K P (op U)
  have recs (V) (v : V ∈ F) (U) (u : U ∈ F) (ne : V ≠ U) :
      s+s ≤ ‖f V - f U‖ :=
    column_separate a p small ((pair U u V v ne.symm).unbase (near U u)) (large V v U u ne)
  refine (ball_count F f e fit (fun U _ => record_small _ _ _ U) recs).trans ?_
  apply Nat.pow_le_pow_right (by decide)
  refine Nat.mul_le_mul_left _ ((column_rank J K P).trans (Nat.mul_le_mul_right _ ?_))
  have v : finrank ℝ P ≤ 4*finrank ℝ Q := forbidden_rank J K Q
  omega

end Sketch
end BGT.Gap.Power.Rotations
