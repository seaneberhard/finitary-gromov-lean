/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ManyRemovals
public import PowerGap.PairSpace
public import PowerGap.EnergySpread

/-! Approximate an almost fixed tensor outside the common exceptional subspace by pair insertions of shorter almost fixed tensors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}

set_option exponentiation.threshold 25000000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

omit [DecidableEq I] [DecidableEq (Rot E)] in
theorem unit_count (big : 6000001 ≤ t) (ord : Fintype.card I ≤ t^1164730)
    (J K : E →L[ℝ] E) :
    2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ power t 1164740 := by
  rw [Fintype.card_prod,Nat.cast_mul]
  have u : (Fintype.card (UnitIndex J K):ℝ) ≤ 4 := by
    simpa only [UnitIndex,Fintype.card_fin] using
      (show (finrank ℝ (pairSpace J K):ℝ) ≤ 4 by exact_mod_cast pair_dim J K)
  have q : (Fintype.card I:ℝ) ≤ power t 1164730 := Nat.cast_le.mpr ord
  refine le_trans ?_ (power_gain big (by decide : 1164730 < 1164740) (by norm_num : (8:ℝ) ≤ 6000001))
  linarith only [q,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]

omit [DecidableEq I] [DecidableEq (Rot E)] in
theorem unit_wide (big : 6000001 ≤ t) (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (J K : E →L[ℝ] E) :
    2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ (power t (spreadDegree t (finrank ℝ E)))^2 := by
  rw [Fintype.card_prod,Nat.cast_mul]
  have u : (Fintype.card (UnitIndex J K):ℝ) ≤ 4 := by
    simpa only [UnitIndex,Fintype.card_fin] using
      (show (finrank ℝ (pairSpace J K):ℝ) ≤ 4 by exact_mod_cast pair_dim J K)
  have q : (Fintype.card I:ℝ) ≤ power t (powerLength t (finrank ℝ E)+20) := Nat.cast_le.mpr ord
  rw [spread_degree_sq]
  refine le_trans ?_ (power_gain big (by omega : powerLength t (finrank ℝ E)+20 < powerLength t (finrank ℝ E)+40) (by norm_num : (8:ℝ) ≤ 6000001))
  linarith only [q,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]

theorem pair_resolution (a : Ready big i h s U J K) (prep : Prepared b a) (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 1164960) (tower t 1164840)⁻¹ Q)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (cost : tower t 1164846*ε ≤ blockTrack t i h*tower t 1164959) :
    ∃ X : Pieces I D J K,
      ‖firstOp Qᗮ.starProjection (T-assemble b c J K X)‖ ≤ 4*(tower t 1164840)⁻¹ ∧
      ∀ q, ‖X q‖ ≤ 6 ∧ ∀ V ∈ relatives s U,
        ‖X q - liftRot b (tails q.1 D) V (X q)‖ ≤ 2*(tower t 1164846*ε) := by
  have small := (unit_wide big ord J K).trans (twice_room big a.rank)
  have tp : 0 < t := by omega
  have pos := (by positivity : 0 < t^1899996).trans_le a.rank
  have sp := assembly_twice b c a.units pos small big a.rank (unit_wide big ord J K)
  obtain ⟨H,⟨X,rfl⟩,bound,move,error⟩ := approximation b c a prep ord
    (inserts_stable b c a.left a.right) (fun _ => inserts_orth b c) sp captures norm fix p cost
  refine ⟨X,error,fun q => ⟨?_,?_⟩⟩
  · exact (part_norm b c a.units X pos small q).trans (by linarith)
  intro V hV
  have d := part_norm b c a.units (X-rotatedParts b V X) pos small q
  rw [map_sub,← assembly_rotate b c (central_rel a.left hV) (central_rel a.right hV)] at d
  exact d.trans (mul_le_mul_of_nonneg_left (move V hV) (by norm_num))

end Sketch
end BGT.Gap.Power.Rotations
