/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MidDeepRecord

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

def inner_deep_start (v : ℕ) := MidDeep.stageCount v-v^28208

theorem inner_deep_slots (big : 6000001 ≤ v) (lo : v^786697 ≤ d) (hi : d ≤ v^827518) :
    inner_deep_start v + blockDepth v MidDeep.blockRank d ≤ MidDeep.stageCount v := by
  let e := Nat.log v d
  have p : 1 < v := by omega
  have l : 786697 ≤ e := Nat.le_log_of_pow_le p lo
  have h : e ≤ 827518 := (Nat.log_mono_right hi).trans_eq (Nat.log_pow p _)
  have z := MidDeep.rank_time big (by omega : 786695 ≤ e) (by omega : e ≤ 950001)
    (rfl : Nat.log v d = e)
  have cost : blockDepth v MidDeep.blockRank d + 2 ≤ v^28208 := by
    refine z.trans (Nat.pow_le_pow_right p.le ?_)
    unfold MidDeep.blockRank MidDeep.splitAt
    split <;> omega
  have space : v^28208 ≤ MidDeep.stageCount v := Nat.pow_le_pow_right p.le (by decide : 28208 ≤ 28208)
  unfold inner_deep_start
  omega

theorem inner_deep_delta (big : 6000001 ≤ v) (start : inner_deep_start v ≤ j) (hi : j < MidDeep.stageCount v) :
    2 ≤ (↑(2^(v^739104):ℕ):ℝ)*(MidDeep.outer big).δ j := by
  apply geometric_floor _ hi.le
  have room : MidDeep.stageCount v - j + 2 ≤ v^28209 := by
    unfold inner_deep_start at start
    have p := Nat.le_self_pow (by decide : (28208:ℕ) ≠ 0) v
    have m := Nat.mul_le_mul_right (v^28208) (show 2 ≤ v by omega)
    rw [pow_succ' v 28208]
    omega
  refine (Nat.mul_le_mul_right _ room).trans ?_
  rw [← pow_add]

theorem inner_deep_dense (_big : 6000001 ≤ v) (d : ℕ) :
    d*v^1736698 ≤ v^950001*(d*v^786697) := by
  rw [mul_left_comm,← pow_add]

end Sketch
end BGT.Gap.Power.Rotations
