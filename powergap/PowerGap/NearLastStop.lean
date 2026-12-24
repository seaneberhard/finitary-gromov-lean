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

def near_last_start (v : ℕ) := NearLast.stageCount v-v^2464

theorem near_last_slots (big : 6000001 ≤ v) (lo : v^243437 ≤ d) (hi : d ≤ v^244868) :
    near_last_start v + blockDepth v NearLast.blockRank d ≤ NearLast.stageCount v := by
  let e := Nat.log v d
  have p : 1 < v := by omega
  have l : 243437 ≤ e := Nat.le_log_of_pow_le p lo
  have h : e ≤ 244868 := (Nat.log_mono_right hi).trans_eq (Nat.log_pow p _)
  have z := NearLast.rank_time big (by omega : 243435 ≤ e) (by omega : e ≤ 300001)
    (rfl : Nat.log v d = e)
  have cost : blockDepth v NearLast.blockRank d + 2 ≤ v^2464 := by
    refine z.trans (Nat.pow_le_pow_right p.le ?_)
    unfold NearLast.blockRank NearLast.splitAt
    split <;> omega
  have space : v^2464 ≤ NearLast.stageCount v := Nat.pow_le_pow_right p.le (by decide : 2464 ≤ 2464)
  unfold near_last_start
  omega

theorem near_last_delta (big : 6000001 ≤ v) (start : near_last_start v ≤ j) (hi : j < NearLast.stageCount v) :
    2 ≤ (↑(2^(v^237947):ℕ):ℝ)*(NearLast.outer big).δ j := by
  apply geometric_floor _ hi.le
  have room : NearLast.stageCount v - j + 2 ≤ v^2465 := by
    unfold near_last_start at start
    have p := Nat.le_self_pow (by decide : (2464:ℕ) ≠ 0) v
    have m := Nat.mul_le_mul_right (v^2464) (show 2 ≤ v by omega)
    rw [pow_succ' v 2464]
    omega
  refine (Nat.mul_le_mul_right _ room).trans ?_
  rw [← pow_add]

theorem near_last_dense (_big : 6000001 ≤ v) (d : ℕ) :
    d*v^543438 ≤ v^300001*(d*v^243437) := by
  rw [mul_left_comm,← pow_add]

end Sketch
end BGT.Gap.Power.Rotations
