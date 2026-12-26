/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.SuccinctLastPassRecord

/-! The auxiliary rank selection fits into the precision saved on the main pass. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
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

def last_pass_start (v : ℕ) := LastPass.stageCount v-v^5256

theorem last_pass_slots (big : 6000001 ≤ v) (lo : v^817745 ≤ d) (hi : d ≤ v^824027) :
    last_pass_start v + blockDepth v LastPass.blockRank d ≤ LastPass.stageCount v := by
  let e := Nat.log v d
  have p : 1 < v := by omega
  have l : 817745 ≤ e := Nat.le_log_of_pow_le p lo
  have h : e ≤ 824027 := (Nat.log_mono_right hi).trans_eq (Nat.log_pow p _)
  have z := LastPass.rank_time big (by omega : 817743 ≤ e) (by omega : e ≤ 900001)
    (rfl : Nat.log v d = e)
  have cost : blockDepth v LastPass.blockRank d + 2 ≤ v^5256 := by
    refine z.trans (Nat.pow_le_pow_right p.le ?_)
    unfold LastPass.blockRank LastPass.splitAt
    split <;> omega
  have space : v^5256 ≤ LastPass.stageCount v := Nat.pow_le_pow_right p.le (by decide : 5256 ≤ 5256)
  unfold last_pass_start
  omega

theorem last_pass_delta (big : 6000001 ≤ v) (start : last_pass_start v ≤ j) (hi : j < LastPass.stageCount v) :
    2 ≤ (↑(2^(v^348267):ℕ):ℝ)*(LastPass.outer big).δ j := by
  apply geometric_floor _ hi.le
  have room : LastPass.stageCount v - j + 2 ≤ v^5257 := by
    unfold last_pass_start at start
    have p := Nat.le_self_pow (by decide : (5256:ℕ) ≠ 0) v
    have m := Nat.mul_le_mul_right (v^5256) (show 2 ≤ v by omega)
    rw [pow_succ' v 5256]
    omega
  refine (Nat.mul_le_mul_right _ room).trans ?_
  rw [← pow_add]

theorem last_pass_dense (_big : 6000001 ≤ v) (d : ℕ) :
    d*v^1717746 ≤ v^900001*(d*v^817745) := by
  rw [mul_left_comm,← pow_add]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end
