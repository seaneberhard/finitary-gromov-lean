/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BranchMotion

/-! Induct on tensor order. Each call passes its remaining precision allowance to every lower-order coefficient. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct

set_option exponentiation.threshold 25000000

variable {A D E : Type} [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (b : OrthonormalBasis D ℝ E) {Q : Submodule ℝ E} {V : Rot E}
  {t i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem path_step [Finite A] (a : Ready big i h s U J K) (prep : Prepared b a)
    (captures : Captures (relatives s U) id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 1164960) (tower t 1164840)⁻¹ Q)
    (v : Admissible Q J K V) (qmax : q+1 ≤ momentOrder t (finrank ℝ E))
    (prev : PathMove b s U V t i h q) : PathMove b s U V t i h (q+1) := by
  intro I F _ _ _ _ _ c ord r X n ε ep cost fix
  have size := ord.trans qmax
  apply (telescope_slots b c Q v.fix X).trans
  have k : (Fintype.card (I × UnitIndex J K):ℝ) ≤ power t 1164740 :=
    (le_mul_of_one_le_left (by positivity) (by norm_num)).trans (unit_count big (size.trans (moment_order_le big _)) J K)
  apply le_trans _ (path_spend big (size.trans (moment_order_le big _)) k q r)
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun j _ => ?_
  rw [map_sub,focus_rotate]
  have d := tail_card j
  have under : Fintype.card {l // l ≠ j} ≤ q := by omega
  have place : InPlace b (tails j D) s U (focusAt b c j X) ε := by
    intro W hW
    rw [← focus_rotate,← map_sub,LinearIsometryEquiv.norm_map]
    exact fix W hW
  apply (branch_estimate b (tails j D) a prep captures v under (by omega) prev
    (by rwa [LinearIsometryEquiv.norm_map]) place ep r cost).trans
  refine mul_le_mul_of_nonneg_right ?_ (path_positive _ _ _).le
  rw [slotCost,slotCost,Fintype.card_prod,Fintype.card_prod]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.mul_le_mul_right _ d.le)) (by norm_num))

theorem path_move [Finite A] (a : Ready big i h s U J K) (prep : Prepared b a)
    (captures : Captures (relatives s U) id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 1164960) (tower t 1164840)⁻¹ Q)
    (v : Admissible Q J K V) (qmax : q ≤ momentOrder t (finrank ℝ E)) :
    PathMove b s U V t i h q := by
  induction q with
  | zero => exact path_zero b v
  | succ _ ih => exact path_step b a prep captures v qmax (ih (by omega))

end Sketch
end BGT.Gap.Power.Rotations
