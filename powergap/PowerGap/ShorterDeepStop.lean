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

theorem deep_slots (big : 6000001 ≤ v) (lo : v^270923 ≤ d) (hi : d ≤ v^279874) :
    0 + blockDepth v Deep.blockRank d ≤ Deep.stageCount v-v^7435 := by
  let e := Nat.log v d
  have p : 1 < v := by omega
  have l : 270923 ≤ e := Nat.le_log_of_pow_le p lo
  have h : e ≤ 279874 := (Nat.log_mono_right hi).trans_eq (Nat.log_pow p 279874)
  have z := Deep.rank_time big (by omega : 270921 ≤ e) (by omega : e ≤ 300001) (rfl : Nat.log v d = e)
  have cost : blockDepth v Deep.blockRank d + 2 ≤ v^7477 := by
    refine z.trans (Nat.pow_le_pow_right p.le ?_)
    unfold Deep.blockRank Deep.splitAt
    split <;> omega
  have fit : v^7435 ≤ v^7477 := Nat.pow_le_pow_right p.le (by decide)
  have w := Nat.mul_le_mul_right (v^7477) (show 2 ≤ v by omega)
  unfold Deep.stageCount
  rw [pow_succ' v 7477]
  omega

theorem deep_delta (big : 6000001 ≤ v) (hi : j < Deep.stageCount v) :
    2 ≤ (↑(2^(v^129925):ℕ):ℝ)*(Deep.outer big).δ j := by
  apply geometric_floor _ hi.le
  refine (Nat.mul_le_mul_right _ ((Nat.add_le_add_right (Nat.sub_le _ _) 2).trans
    (Deep.stage_total big))).trans ?_
  rw [← pow_add]

theorem deep_dense (_big : 6000001 ≤ v) (d : ℕ) :
    d*v^570924 ≤ v^300001*(d*v^270923) := by
  rw [mul_left_comm,← pow_add]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end
