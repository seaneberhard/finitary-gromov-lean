/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PulsePacking
public import PowerGap.SliceControl

/-! The exceptional directions leave enough space for the binary digits. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

set_option exponentiation.threshold 90000000
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]

omit [DecidableEq (Rot E)] in
theorem slice_slots (big : 6000001 ≤ t) (scale : BlockScale t (finrank ℝ E) e)
    (rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E))) (J K : E →L[ℝ] E) :
    2*(digitRank t e+2*finrank ℝ (forbidden J K Q)*finrank ℝ E) ≤ (t^(e-2))^2 := by
  have lo := scale.lo
  have room := scale.remaining
  have w : finrank ℝ (forbidden J K Q)*finrank ℝ E ≤ 4*digitRank t e := by
    refine (Nat.mul_le_mul ((forbidden_rank J K Q).trans (Nat.mul_le_mul_left _ rank))
      scale.upto).trans ?_
    rw [Nat.mul_assoc,← pow_add,digitRank]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  rw [← pow_mul]
  refine (show 2*(digitRank t e+2*finrank ℝ (forbidden J K Q)*finrank ℝ E)
    ≤ 18*digitRank t e by rw [Nat.mul_assoc 2]; omega).trans ?_
  refine (Nat.mul_le_mul_right _ (by omega : 18 ≤ t)).trans ?_
  rw [digitRank,← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem slice_size (big : 6000001 ≤ t) (hi : e ≤ 3000001) :
    (↑(digitRank t e*2):ℝ) ≤ power t 18000000 := by
  apply Nat.cast_le.mpr
  rw [digitRank,mul_comm]
  refine (Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by omega)

end Sketch
end BGT.Gap.Power.Rotations
