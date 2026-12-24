/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CompactDeepRecord
public import PowerGap.PilotPrelude

/-! The auxiliary rank selection fits into the precision saved on the main pass. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Compact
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

def deep_start (v : ℕ) := Deep.stageCount v-v^3642

theorem deep_slots (big : 6000001 ≤ v) (lo : v^287231 ≤ d) (hi : d ≤ v^290428) :
    deep_start v + blockDepth v Deep.blockRank d ≤ Deep.stageCount v := by
  let e := Nat.log v d
  have p : 1 < v := by omega
  have l : 287231 ≤ e := Nat.le_log_of_pow_le p lo
  have h : e ≤ 290428 := (Nat.log_mono_right hi).trans_eq (Nat.log_pow p _)
  have z := Deep.rank_time big (by omega : 287229 ≤ e) (by omega : e ≤ 300001)
    (rfl : Nat.log v d = e)
  have cost : blockDepth v Deep.blockRank d + 2 ≤ v^3642 := by
    refine z.trans (Nat.pow_le_pow_right p.le ?_)
    unfold Deep.blockRank Deep.splitAt
    split <;> omega
  have space : v^3642 ≤ Deep.stageCount v := Nat.pow_le_pow_right p.le (by decide : 3642 ≤ 3642)
  unfold deep_start
  omega

theorem deep_delta (big : 6000001 ≤ v) (start : deep_start v ≤ j) (hi : j < Deep.stageCount v) :
    2 ≤ (↑(2^(v^67984):ℕ):ℝ)*(Deep.outer big).δ j := by
  apply geometric_floor _ hi.le
  have room : Deep.stageCount v - j + 2 ≤ v^3643 := by
    unfold deep_start at start
    have p := Nat.le_self_pow (by decide : (3642:ℕ) ≠ 0) v
    have m := Nat.mul_le_mul_right (v^3642) (show 2 ≤ v by omega)
    rw [pow_succ' v 3642]
    omega
  refine (Nat.mul_le_mul_right _ room).trans ?_
  rw [← pow_add]

theorem deep_dense (_big : 6000001 ≤ v) (d : ℕ) :
    d*v^587232 ≤ v^300001*(d*v^287231) := by
  rw [mul_left_comm,← pow_add]

end Sketch
end BGT.Gap.Power.Rotations.Compact
end
