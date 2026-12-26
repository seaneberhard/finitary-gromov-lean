/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.NearLastRecord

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

def near_last_start (v : ℕ) := NearLast.stageCount v-v^4018

theorem near_last_slots (big : 6000001 ≤ v) (lo : v^768181 ≤ d) (hi : d ≤ v^772718) :
    near_last_start v + blockDepth v NearLast.blockRank d ≤ NearLast.stageCount v := by
  let e := Nat.log v d
  have p : 1 < v := by omega
  have l : 768181 ≤ e := Nat.le_log_of_pow_le p lo
  have h : e ≤ 772718 := (Nat.log_mono_right hi).trans_eq (Nat.log_pow p _)
  have z := NearLast.rank_time big (by omega : 768179 ≤ e) (by omega : e ≤ 950001)
    (rfl : Nat.log v d = e)
  have cost : blockDepth v NearLast.blockRank d + 2 ≤ v^4018 := by
    refine z.trans (Nat.pow_le_pow_right p.le ?_)
    unfold NearLast.blockRank NearLast.splitAt
    split <;> omega
  have space : v^4018 ≤ NearLast.stageCount v := Nat.pow_le_pow_right p.le (by decide : 4018 ≤ 4018)
  unfold near_last_start
  omega

theorem near_last_delta (big : 6000001 ≤ v) (start : near_last_start v ≤ j) (hi : j < NearLast.stageCount v) :
    2 ≤ (↑(2^(v^751948):ℕ):ℝ)*(NearLast.outer big).δ j := by
  apply geometric_floor _ hi.le
  have room : NearLast.stageCount v - j + 2 ≤ v^4019 := by
    unfold near_last_start at start
    have p := Nat.le_self_pow (by decide : (4018:ℕ) ≠ 0) v
    have m := Nat.mul_le_mul_right (v^4018) (show 2 ≤ v by omega)
    rw [pow_succ' v 4018]
    omega
  refine (Nat.mul_le_mul_right _ room).trans ?_
  rw [← pow_add]

theorem near_last_dense (_big : 6000001 ≤ v) (d : ℕ) :
    d*v^1718182 ≤ v^950001*(d*v^768181) := by
  rw [mul_left_comm,← pow_add]

end Sketch
end BGT.Gap.Power.Rotations
