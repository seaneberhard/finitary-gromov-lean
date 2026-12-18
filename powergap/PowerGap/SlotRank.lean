/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SlotEnergy
public import PowerGap.PairSpace

/-! Bound the projection of any vector in the insertion space uniformly over the subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct ContinuousLinearMap
variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {V : Rot E}

variable {j k : I} {P : Submodule ℝ E} {M N : E ⊗[ℝ] E}

theorem insertion_rank (jk : ScalarList J K) (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ))
    (P : Submodule ℝ E) (H : E ⊗[ℝ] F) (h : H ∈ inserts b c J K) :
    (finrank ℝ E:ℝ)*‖firstOp P.starProjection H‖^2 ≤
      (4*(finrank ℝ P:ℝ)+Fintype.card (I × UnitIndex J K))*(2*‖H‖^2) := by
  obtain ⟨X,rfl⟩ := h
  let Y : I × UnitIndex J K → E ⊗[ℝ] F := fun a =>
    insertPair b c a.1 (unitTensor J K a.2) (X a)
  let Z := fun a => firstOp P.starProjection (Y a)
  have n (a) : ‖Y a‖ = ‖X a‖ := by rw [show Y a = insertPair _ _ _ _ _ from rfl,
    insert_norm,unit_norm,mul_one]
  have u : (Fintype.card (UnitIndex J K):ℝ) ≤ 4 := by
    simpa only [UnitIndex,Fintype.card_fin] using
      (show (finrank ℝ (pairSpace J K):ℝ) ≤ 4 by exact_mod_cast pair_dim J K)
  have e := square_energy (X := Y) (by positivity) small
    (fun i j h => by rw [n,n]; exact piece_cross b c jk X i j h)
  change (finrank ℝ E:ℝ)*‖firstOp P.starProjection (∑ a, Y a)‖^2 ≤ _*(2*‖∑ a, Y a‖^2)
  rw [first_finite_sum]
  refine le_trans (grouped_rank (Nat.cast_nonneg (finrank ℝ P)) Z (fun i => ‖Y i‖)
    ?_ ?_ (fun i => norm_nonneg _)) ?_
  · intro i j _
    rw [n,n]
    refine (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by positivity)).trans ?_
    have w (a : I × UnitIndex J K) :
        √(finrank ℝ E:ℝ)*‖Z a‖ ≤ √(finrank ℝ P:ℝ)*‖X a‖ := single_projected b c jk P _ _ _
    have f := mul_le_mul (w i) (w j) (by positivity) (by positivity)
    rwa [mul_mul_mul_comm,Real.mul_self_sqrt (by positivity),mul_mul_mul_comm
      (√(finrank ℝ P:ℝ)),Real.mul_self_sqrt (by positivity)] at f
  · intro i j ne
    rw [n,n]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
      (projected_piece b c pos (Ne.symm ne) jk P i.2 j.2 (X i) (X j))

  · exact mul_le_mul (add_le_add_left (mul_le_mul_of_nonneg_right u (by positivity)) _) e
      (by positivity) (by positivity)

end Sketch
end BGT.Gap.Power.Rotations
