/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.NearLongRecord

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

theorem intermediate_slots (big : 6000001 ≤ v) (lo : v^768199 ≤ d) (hi : d ≤ v^950001) :
    0 + blockDepth v NearLong.blockRank d ≤ NearLong.stageCount v-v^122192 := by
  let e := Nat.log v d
  have p : 1 < v := by omega
  have l : 768199 ≤ e := Nat.le_log_of_pow_le p lo
  have h : e ≤ 950001 := (Nat.log_mono_right hi).trans_eq (Nat.log_pow p 950001)
  have z := NearLong.rank_time big (by omega : 768197 ≤ e) h (rfl : Nat.log v d = e)
  have cost : blockDepth v NearLong.blockRank d + 2 ≤ v^122194 := by
    refine z.trans (Nat.pow_le_pow_right p.le ?_)
    unfold NearLong.blockRank NearLong.splitAt
    split <;> omega
  have fit : v^122192 ≤ v^122194 := Nat.pow_le_pow_right p.le (by decide)
  have w := Nat.mul_le_mul_right (v^122194) (show 2 ≤ v by omega)
  unfold NearLong.stageCount
  rw [pow_succ' v 122194]
  omega

theorem intermediate_delta (big : 6000001 ≤ v) (hi : j < NearLong.stageCount v) :
    2 ≤ (↑(2^(v^751963):ℕ):ℝ)*(NearLong.outer big).δ j := by
  apply geometric_floor _ hi.le
  refine (Nat.mul_le_mul_right _ ((Nat.add_le_add_right (Nat.sub_le _ _) 2).trans
    (NearLong.stage_total big))).trans ?_
  rw [← pow_add]

theorem intermediate_dense (_big : 6000001 ≤ v) (d : ℕ) :
    d*v^1718200 ≤ v^950001*(d*v^768199) := by
  rw [mul_left_comm,← pow_add]

end Sketch
end BGT.Gap.Power.Rotations
