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

set_option exponentiation.threshold 1200000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 600001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

omit [DecidableEq I] [DecidableEq (Rot E)] in
theorem unit_count (big : 600001 ≤ t) (ord : Fintype.card I ≤ t^108960)
    (J K : E →L[ℝ] E) :
    2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ power t 108970 := by
  rw [Fintype.card_prod,Nat.cast_mul]
  have u : (Fintype.card (UnitIndex J K):ℝ) ≤ 4 := by
    simpa only [UnitIndex,Fintype.card_fin] using
      (show (finrank ℝ (pairSpace J K):ℝ) ≤ 4 by exact_mod_cast pair_dim J K)
  have q : (Fintype.card I:ℝ) ≤ power t 108960 := Nat.cast_le.mpr ord
  refine le_trans ?_ (power_gain big (by decide : 108960 < 108970) (by norm_num : (8:ℝ) ≤ 600001))
  linarith only [q,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]

theorem unit_room {n : ℕ} (dim : t^218898 ≤ n) (big : 600001 ≤ t) :
    power t 108970 ≤ √(n:ℝ) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq,power_mul]
  exact (power_mono big (by decide : 108970+108970 ≤ 218898)).trans (Nat.cast_le.mpr dim)

omit [DecidableEq I] [DecidableEq (Rot E)] in
theorem unit_wide (big : 600001 ≤ t) (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (J K : E →L[ℝ] E) :
    2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ (power t (spreadDegree t (finrank ℝ E)))^2 := by
  rw [Fintype.card_prod,Nat.cast_mul]
  have u : (Fintype.card (UnitIndex J K):ℝ) ≤ 4 := by
    simpa only [UnitIndex,Fintype.card_fin] using
      (show (finrank ℝ (pairSpace J K):ℝ) ≤ 4 by exact_mod_cast pair_dim J K)
  have q : (Fintype.card I:ℝ) ≤ power t (powerLength t (finrank ℝ E)+20) := Nat.cast_le.mpr ord
  rw [spread_degree_sq]
  refine le_trans ?_ (power_gain big (by omega : powerLength t (finrank ℝ E)+20 < powerLength t (finrank ℝ E)+40) (by norm_num : (8:ℝ) ≤ 600001))
  linarith only [q,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]

theorem pair_resolution (a : Ready big i h s U J K) (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (captures : Captures (relatives s U) _root_.id (t^190650)
      (scalarTrack t i h*tower t 109190) (tower t 109070)⁻¹ Q)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (cost : tower t 109076*ε ≤ scalarTrack t i h*tower t 109189) :
    ∃ X : Pieces I D J K,
      ‖firstOp Qᗮ.starProjection (T-assemble b c J K X)‖ ≤ 4*(tower t 109070)⁻¹ ∧
      ∀ q, ‖X q‖ ≤ 6 ∧ ∀ V ∈ relatives s U,
        ‖X q - liftRot b (tails q.1 D) V (X q)‖ ≤ 2*(tower t 109076*ε) := by
  have n := unit_count big (ord.trans (moment_order_le big _)) J K
  have small := n.trans (unit_room a.rank big)
  have tp : 0 < t := by omega
  have pos := (by positivity : 0 < t^218898).trans_le a.rank
  have sp := assembly_wide b c a.units pos small big a.rank (unit_wide big ord J K)
  obtain ⟨H,⟨X,rfl⟩,bound,move,error⟩ := approximation b c a ord
    (inserts_stable b c a.left a.right) (fun _ => inserts_orth b c) sp captures norm fix p cost
  refine ⟨X,error,fun q => ⟨?_,?_⟩⟩
  · exact (part_norm b c a.units X pos small q).trans (by linarith)
  intro V hV
  have d := part_norm b c a.units (X-rotatedParts b V X) pos small q
  rw [map_sub,← assembly_rotate b c (central_rel a.left hV) (central_rel a.right hV)] at d
  exact d.trans (mul_le_mul_of_nonneg_left (move V hV) (by norm_num))

end Sketch
end BGT.Gap.Power.Rotations
