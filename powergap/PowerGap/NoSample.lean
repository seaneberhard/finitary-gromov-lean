/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PairLists
public import PowerGap.TurnPrice
public import PowerGap.ScaledRoom

/-! A large adjusted family cannot have a flat unit tensor with the stated tests and pairwise slices. The case of no remaining slots is included. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct Submodule

set_option exponentiation.threshold 25000000

variable {t i h d k : ℕ} {big : 6000001 ≤ t} {L E : Type} [Finite L]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {r s : Finset L} {U : L → Rot E} {J K : E →L[ℝ] E}
  {Y : E ⊗[ℝ] E}

theorem anchor_square_budget (big : 6000001 ≤ t) (dim : d ≤ t^3000001)
    (rk : k*t^(turnRank t d) ≤ d) : k*k ≤ d*t^1899919 := by
  have tp : 0 < t := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < t^((turnRank t d)+(turnRank t d)) by positivity)
  rw [pow_add, mul_mul_mul_comm k k, mul_assoc d, ← pow_add, ← pow_add]
  exact (Nat.mul_le_mul rk rk).trans (Nat.mul_le_mul_left d (turns_fit big dim))

theorem recording_room (big : 6000001 ≤ t) (dp : 0 < d)
    (dim : d ≤ t^3000001) (rk : k*t^(turnRank t d) ≤ d) :
    (turns t d)*(d*t^1899968) + (18+3)*(k*k) < d*t^1899997 := by
  have p : 1 < t := by omega
  have b : (18+3)*t^1899919 ≤ t^1899971 := by
    refine (Nat.mul_le_mul (show 18+3 ≤ t by omega) le_rfl).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have c : (turns t d)*t^1899968 ≤ t^1899971 := by
    refine (Nat.mul_le_mul (show (turns t d) ≤ t from (turns_bound _ _).2.trans (by omega)) le_rfl).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have h : (turns t d)*t^1899968 + (18+3)*t^1899919 < t^1899997 :=
    ((Nat.add_le_add c b).trans
    (power_add (k := 1899974) p (by decide) (by decide))).trans_lt
      (Nat.pow_lt_pow_right p (by decide))
  refine lt_of_le_of_lt (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (anchor_square_budget big dim rk)) _) ?_
  rw [mul_left_comm (turns t d),mul_left_comm (18+3),← Nat.mul_add]
  exact Nat.mul_lt_mul_of_pos_left h dp

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [DecidableEq (Rot E)] {b : OrthonormalBasis D ℝ E} {v : (I → D) → E}

theorem no_sample (a : Ready big i h s U J K)
    (ord : Fintype.card I ≤ t^65) (norm : ∑ x, ‖v x‖^2 = 1)
    (flat : (finrank ℝ E : ℝ)*‖mat (raw v)‖ ≤ 10)
    (fixed : moves (relatives s U) id v (blockTrack t i h*tower t 1164960))
    (test : ∀ V ∈ relatives s U, TracksTest b v V (blockTrack t i h*tower t 1164960))
    (pairs : ∀ j : I,
      moves (relatives s U) (fun V => congrIsometry V V) (reframe (splitAt j D) b v)
        (blockTrack t i h*tower t 1164960))
    (harm : ∀ j : I, ∀ y, PairHarmonic J K (reframe (splitAt j D) b v y)) :
    False := by
  have tp : 0 < t := by omega
  have : Nonempty D := Fintype.card_pos_iff.mp
    (((by positivity : 0 < t^1899996).trans_le a.rank).trans_eq
      (Module.finrank_eq_card_basis b.toBasis))
  obtain ⟨u,near,en⟩ := mass_lists a b ord norm.le flat pairs harm
  have small := sampled_fit a norm flat fixed near
  have allowed : Fintype.card I ≤ t^1164730 := ord.trans (Nat.pow_le_pow_right tp (by decide))
  have fee : Fintype.card I*t^1899864 ≤ t^1899939 := by
    refine (Nat.mul_le_mul_right _ ord).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right tp (by decide)
  obtain ⟨k,rk,cost⟩ := turned_price a b allowed (by decide : 1899864 ≤ 3000001) fee test u en (tilt_discard (m := 508) big (defect_symm _ _) small)
  have dp := (by positivity : 0 < t^1899996).trans_le a.rank
  exact (a.bits.trans cost).not_gt
    (Nat.pow_lt_pow_right (by decide) (recording_room big dp a.dim rk))

end Sketch
end BGT.Gap.Power.Rotations
