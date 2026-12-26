/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LowLongRecord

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

theorem affluent_slots (big : 6000001 ≤ v) (lo : v^812297 ≤ d) (hi : d ≤ v^950001) :
    0 + blockDepth v LowLong.blockRank d ≤ LowLong.stageCount v-v^92793 := by
  let e := Nat.log v d
  have p : 1 < v := by omega
  have l : 812297 ≤ e := Nat.le_log_of_pow_le p lo
  have h : e ≤ 950001 := (Nat.log_mono_right hi).trans_eq (Nat.log_pow p 950001)
  have z := LowLong.rank_time big (by omega : 812295 ≤ e) h (rfl : Nat.log v d = e)
  have cost : blockDepth v LowLong.blockRank d + 2 ≤ v^92795 := by
    refine z.trans (Nat.pow_le_pow_right p.le ?_)
    unfold LowLong.blockRank LowLong.splitAt
    split <;> omega
  have fit : v^92793 ≤ v^92795 := Nat.pow_le_pow_right p.le (by decide)
  have w := Nat.mul_le_mul_right (v^92795) (show 2 ≤ v by omega)
  unfold LowLong.stageCount
  rw [pow_succ' v 92795]
  omega

theorem affluent_delta (big : 6000001 ≤ v) (hi : j < LowLong.stageCount v) :
    2 ≤ (↑(2^(v^685914):ℕ):ℝ)*(LowLong.outer big).δ j := by
  apply geometric_floor _ hi.le
  refine (Nat.mul_le_mul_right _ ((Nat.add_le_add_right (Nat.sub_le _ _) 2).trans
    (LowLong.stage_total big))).trans ?_
  rw [← pow_add]

theorem affluent_dense (_big : 6000001 ≤ v) (d : ℕ) :
    d*v^1762298 ≤ v^950001*(d*v^812297) := by
  rw [mul_left_comm,← pow_add]

end Sketch
end BGT.Gap.Power.Rotations
