/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LowDeepRecord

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

def low_deep_start (v : ℕ) := LowDeep.stageCount v-v^23189

theorem low_deep_slots (big : 6000001 ≤ v) (lo : v^812291 ≤ d) (hi : d ≤ v^845584) :
    low_deep_start v + blockDepth v LowDeep.blockRank d ≤ LowDeep.stageCount v := by
  let e := Nat.log v d
  have p : 1 < v := by omega
  have l : 812291 ≤ e := Nat.le_log_of_pow_le p lo
  have h : e ≤ 845584 := (Nat.log_mono_right hi).trans_eq (Nat.log_pow p _)
  have z := LowDeep.rank_time big (by omega : 812289 ≤ e) (by omega : e ≤ 950001)
    (rfl : Nat.log v d = e)
  have cost : blockDepth v LowDeep.blockRank d + 2 ≤ v^23189 := by
    refine z.trans (Nat.pow_le_pow_right p.le ?_)
    unfold LowDeep.blockRank LowDeep.splitAt
    split <;> omega
  have space : v^23189 ≤ LowDeep.stageCount v := Nat.pow_le_pow_right p.le (by decide : 23189 ≤ 23189)
  unfold low_deep_start
  omega

theorem low_deep_delta (big : 6000001 ≤ v) (start : low_deep_start v ≤ j) (hi : j < LowDeep.stageCount v) :
    2 ≤ (↑(2^(v^685909):ℕ):ℝ)*(LowDeep.outer big).δ j := by
  apply geometric_floor _ hi.le
  have room : LowDeep.stageCount v - j + 2 ≤ v^23190 := by
    unfold low_deep_start at start
    have p := Nat.le_self_pow (by decide : (23189:ℕ) ≠ 0) v
    have m := Nat.mul_le_mul_right (v^23189) (show 2 ≤ v by omega)
    rw [pow_succ' v 23189]
    omega
  refine (Nat.mul_le_mul_right _ room).trans ?_
  rw [← pow_add]

theorem low_deep_dense (_big : 6000001 ≤ v) (d : ℕ) :
    d*v^1762292 ≤ v^950001*(d*v^812291) := by
  rw [mul_left_comm,← pow_add]

end Sketch
end BGT.Gap.Power.Rotations
