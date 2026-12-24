/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LatestDeepRecord
public import PowerGap.PilotPrelude

/-! The auxiliary rank selection fits into the precision saved on the main pass. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Latest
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

def deep_start (v : ℕ) := Deep.stageCount v-v^4618

theorem deep_slots (big : 6000001 ≤ v) (lo : v^281369 ≤ d) (hi : d ≤ v^286031) :
    deep_start v + blockDepth v Deep.blockRank d ≤ Deep.stageCount v := by
  let e := Nat.log v d
  have p : 1 < v := by omega
  have l : 281369 ≤ e := Nat.le_log_of_pow_le p lo
  have h : e ≤ 286031 := (Nat.log_mono_right hi).trans_eq (Nat.log_pow p _)
  have z := Deep.rank_time big (by omega : 281367 ≤ e) (by omega : e ≤ 300001)
    (rfl : Nat.log v d = e)
  have cost : blockDepth v Deep.blockRank d + 2 ≤ v^4618 := by
    refine z.trans (Nat.pow_le_pow_right p.le ?_)
    unfold Deep.blockRank Deep.splitAt
    split <;> omega
  have space : v^4618 ≤ Deep.stageCount v := Nat.pow_le_pow_right p.le (by decide : 4618 ≤ 4618)
  unfold deep_start
  omega

theorem deep_delta (big : 6000001 ≤ v) (start : deep_start v ≤ j) (hi : j < Deep.stageCount v) :
    2 ≤ (↑(2^(v^102489):ℕ):ℝ)*(Deep.outer big).δ j := by
  apply geometric_floor _ hi.le
  have room : Deep.stageCount v - j + 2 ≤ v^4619 := by
    unfold deep_start at start
    have p := Nat.le_self_pow (by decide : (4618:ℕ) ≠ 0) v
    have m := Nat.mul_le_mul_right (v^4618) (show 2 ≤ v by omega)
    rw [pow_succ' v 4618]
    omega
  refine (Nat.mul_le_mul_right _ room).trans ?_
  rw [← pow_add]

theorem deep_dense (_big : 6000001 ≤ v) (d : ℕ) :
    d*v^581370 ≤ v^300001*(d*v^281369) := by
  rw [mul_left_comm,← pow_add]

end Sketch
end BGT.Gap.Power.Rotations.Latest
end
