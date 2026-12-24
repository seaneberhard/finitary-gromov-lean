/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FasterLastPassRecord
public import PowerGap.PilotPrelude

/-! The auxiliary rank selection fits into the precision saved on the main pass. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Faster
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

def last_pass_start (v : ℕ) := LastPass.stageCount v-v^2875

theorem last_pass_slots (big : 6000001 ≤ v) (lo : v^273527 ≤ d) (hi : d ≤ v^275574) :
    last_pass_start v + blockDepth v LastPass.blockRank d ≤ LastPass.stageCount v := by
  let e := Nat.log v d
  have p : 1 < v := by omega
  have l : 273527 ≤ e := Nat.le_log_of_pow_le p lo
  have h : e ≤ 275574 := (Nat.log_mono_right hi).trans_eq (Nat.log_pow p _)
  have z := LastPass.rank_time big (by omega : 273525 ≤ e) (by omega : e ≤ 300001)
    (rfl : Nat.log v d = e)
  have cost : blockDepth v LastPass.blockRank d + 2 ≤ v^2875 := by
    refine z.trans (Nat.pow_le_pow_right p.le ?_)
    unfold LastPass.blockRank LastPass.splitAt
    split <;> omega
  have space : v^2875 ≤ LastPass.stageCount v := Nat.pow_le_pow_right p.le (by decide : 2875 ≤ 2875)
  unfold last_pass_start
  omega

theorem last_pass_delta (big : 6000001 ≤ v) (start : last_pass_start v ≤ j) (hi : j < LastPass.stageCount v) :
    2 ≤ (↑(2^(v^118982):ℕ):ℝ)*(LastPass.outer big).δ j := by
  apply geometric_floor _ hi.le
  have room : LastPass.stageCount v - j + 2 ≤ v^2876 := by
    unfold last_pass_start at start
    have p := Nat.le_self_pow (by decide : (2875:ℕ) ≠ 0) v
    have m := Nat.mul_le_mul_right (v^2875) (show 2 ≤ v by omega)
    rw [pow_succ' v 2875]
    omega
  refine (Nat.mul_le_mul_right _ room).trans ?_
  rw [← pow_add]

theorem last_pass_dense (_big : 6000001 ≤ v) (d : ℕ) :
    d*v^573528 ≤ v^300001*(d*v^273527) := by
  rw [mul_left_comm,← pow_add]

end Sketch
end BGT.Gap.Power.Rotations.Faster
end
