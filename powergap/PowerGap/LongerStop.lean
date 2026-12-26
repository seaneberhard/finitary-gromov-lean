/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LongerRecord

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

theorem longer_slots (big : 6000001 ≤ v) (lo : v^763591 ≤ d) (hi : d ≤ v^950001) :
    0 + blockDepth v Longer.blockRank d ≤ Longer.stageCount v-v^125264 := by
  let e := Nat.log v d
  have p : 1 < v := by omega
  have l : 763591 ≤ e := Nat.le_log_of_pow_le p lo
  have h : e ≤ 950001 := (Nat.log_mono_right hi).trans_eq (Nat.log_pow p 950001)
  have z := Longer.rank_time big (by omega : 763589 ≤ e) h (rfl : Nat.log v d = e)
  have cost : blockDepth v Longer.blockRank d + 2 ≤ v^125266 := by
    refine z.trans (Nat.pow_le_pow_right p.le ?_)
    unfold Longer.blockRank Longer.splitAt
    split <;> omega
  have fit : v^125264 ≤ v^125266 := Nat.pow_le_pow_right p.le (by decide)
  have w := Nat.mul_le_mul_right (v^125266) (show 2 ≤ v by omega)
  unfold Longer.stageCount
  rw [pow_succ' v 125266]
  omega

theorem longer_delta (big : 6000001 ≤ v) (hi : j < Longer.stageCount v) :
    2 ≤ (↑(2^(v^761255):ℕ):ℝ)*(Longer.outer big).δ j := by
  apply geometric_floor _ hi.le
  refine (Nat.mul_le_mul_right _ ((Nat.add_le_add_right (Nat.sub_le _ _) 2).trans
    (Longer.stage_total big))).trans ?_
  rw [← pow_add]

theorem longer_dense (_big : 6000001 ≤ v) (d : ℕ) :
    d*v^1713592 ≤ v^950001*(d*v^763591) := by
  rw [mul_left_comm,← pow_add]

end Sketch
end BGT.Gap.Power.Rotations
