/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.ShorterDeepRecord

/-! The auxiliary rank selection fits into the precision saved on the main pass. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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

def deep_start (v : ℕ) := Deep.stageCount v-v^5212

theorem deep_slots (big : 6000001 ≤ v) (lo : v^277805 ≤ d) (hi : d ≤ v^283358) :
    deep_start v + blockDepth v Deep.blockRank d ≤ Deep.stageCount v := by
  let e := Nat.log v d
  have p : 1 < v := by omega
  have l : 277805 ≤ e := Nat.le_log_of_pow_le p lo
  have h : e ≤ 283358 := (Nat.log_mono_right hi).trans_eq (Nat.log_pow p _)
  have z := Deep.rank_time big (by omega : 277803 ≤ e) (by omega : e ≤ 300001)
    (rfl : Nat.log v d = e)
  have cost : blockDepth v Deep.blockRank d + 2 ≤ v^5212 := by
    refine z.trans (Nat.pow_le_pow_right p.le ?_)
    unfold Deep.blockRank Deep.splitAt
    split <;> omega
  have space : v^5212 ≤ Deep.stageCount v := Nat.pow_le_pow_right p.le (by decide : 5212 ≤ 5212)
  unfold deep_start
  omega

theorem deep_delta (big : 6000001 ≤ v) (start : deep_start v ≤ j) (hi : j < Deep.stageCount v) :
    2 ≤ (↑(2^(v^126652):ℕ):ℝ)*(Deep.outer big).δ j := by
  apply geometric_floor _ hi.le
  have room : Deep.stageCount v - j + 2 ≤ v^5213 := by
    unfold deep_start at start
    have p := Nat.le_self_pow (by decide : (5212:ℕ) ≠ 0) v
    have m := Nat.mul_le_mul_right (v^5212) (show 2 ≤ v by omega)
    rw [pow_succ' v 5212]
    omega
  refine (Nat.mul_le_mul_right _ room).trans ?_
  rw [← pow_add]

theorem deep_dense (_big : 6000001 ≤ v) (d : ℕ) :
    d*v^577806 ≤ v^300001*(d*v^277805) := by
  rw [mul_left_comm,← pow_add]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end
