/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.NearNextRecord

/-! The auxiliary rank selection fits into the precision saved on the main pass. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t u v d i j q : ℕ}
variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s y : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {ρ : ℝ}
variable [DecidableEq (Rot F)]

theorem near_next_slots (big : 6000001 ≤ v) (lo : v^768187 ≤ d) (hi : d ≤ v^786350) :
    0 + blockDepth v NearNext.blockRank d ≤ NearNext.stageCount v-v^13099 := by
  let e := Nat.log v d
  have p : 1 < v := by omega
  have l : 768187 ≤ e := Nat.le_log_of_pow_le p lo
  have h : e ≤ 786350 := (Nat.log_mono_right hi).trans_eq (Nat.log_pow p 786350)
  have z := NearNext.rank_time big (by omega : 768185 ≤ e) (by omega : e ≤ 950001) (rfl : Nat.log v d = e)
  have cost : blockDepth v NearNext.blockRank d + 2 ≤ v^13101 := by
    refine z.trans (Nat.pow_le_pow_right p.le ?_)
    unfold NearNext.blockRank NearNext.splitAt
    split <;> omega
  have fit : v^13099 ≤ v^13101 := Nat.pow_le_pow_right p.le (by decide)
  have w := Nat.mul_le_mul_right (v^13101) (show 2 ≤ v by omega)
  unfold NearNext.stageCount
  rw [pow_succ' v 13101]
  omega

theorem near_next_delta (big : 6000001 ≤ v) (hi : j < NearNext.stageCount v) :
    2 ≤ (↑(2^(v^751953):ℕ):ℝ)*(NearNext.outer big).δ j := by
  apply geometric_floor _ hi.le
  refine (Nat.mul_le_mul_right _ ((Nat.add_le_add_right (Nat.sub_le _ _) 2).trans
    (NearNext.stage_total big))).trans ?_
  rw [← pow_add]

theorem near_next_dense (_big : 6000001 ≤ v) (d : ℕ) :
    d*v^1718188 ≤ v^950001*(d*v^768187) := by
  rw [mul_left_comm,← pow_add]

end Sketch
end BGT.Gap.Power.Rotations
