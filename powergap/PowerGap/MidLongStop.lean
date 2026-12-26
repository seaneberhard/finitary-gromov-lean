/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MidLongRecord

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

theorem denser_slots (big : 6000001 ≤ v) (lo : v^786703 ≤ d) (hi : d ≤ v^950001) :
    0 + blockDepth v MidLong.blockRank d ≤ MidLong.stageCount v-v^109856 := by
  let e := Nat.log v d
  have p : 1 < v := by omega
  have l : 786703 ≤ e := Nat.le_log_of_pow_le p lo
  have h : e ≤ 950001 := (Nat.log_mono_right hi).trans_eq (Nat.log_pow p 950001)
  have z := MidLong.rank_time big (by omega : 786701 ≤ e) h (rfl : Nat.log v d = e)
  have cost : blockDepth v MidLong.blockRank d + 2 ≤ v^109858 := by
    refine z.trans (Nat.pow_le_pow_right p.le ?_)
    unfold MidLong.blockRank MidLong.splitAt
    split <;> omega
  have fit : v^109856 ≤ v^109858 := Nat.pow_le_pow_right p.le (by decide)
  have w := Nat.mul_le_mul_right (v^109858) (show 2 ≤ v by omega)
  unfold MidLong.stageCount
  rw [pow_succ' v 109858]
  omega

theorem denser_delta (big : 6000001 ≤ v) (hi : j < MidLong.stageCount v) :
    2 ≤ (↑(2^(v^739109):ℕ):ℝ)*(MidLong.outer big).δ j := by
  apply geometric_floor _ hi.le
  refine (Nat.mul_le_mul_right _ ((Nat.add_le_add_right (Nat.sub_le _ _) 2).trans
    (MidLong.stage_total big))).trans ?_
  rw [← pow_add]

theorem denser_dense (_big : 6000001 ≤ v) (d : ℕ) :
    d*v^1736704 ≤ v^950001*(d*v^786703) := by
  rw [mul_left_comm,← pow_add]

end Sketch
end BGT.Gap.Power.Rotations
