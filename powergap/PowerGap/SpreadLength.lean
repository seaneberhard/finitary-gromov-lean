/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.StairLength

/-! The additional conjugators fit inside the first length in the schedule. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000


theorem spread_length (big : 6000001 ≤ t) (q j : ℕ) :
    (coarseBlock t q+coarseBlock t q)*stairLength t (2^(t^4)) 33 ≤ orbitLength t q j := by
  let k := 742001+34*371001
  let L := 2^(t^4)
  have a : stairLength t L 33 ≤ L*stairLength t 1 33 := by
    unfold stairLength
    rw [mul_left_comm L]
    apply Nat.mul_le_mul_left
    have s : 1 ≤ L := one_le_pow₀ (by decide)
    omega
  refine (Nat.mul_le_mul_left _ a).trans ?_
  rw [mul_left_comm]
  refine (Nat.mul_le_mul_left _ (stair_length big q 33)).trans ?_
  change L*(t^k*(q+1)) ≤ _
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ ?_).trans (orbit_floor t q j)
  have room : k ≤ t^2 := (by decide : k ≤ 6000001^2).trans (Nat.pow_le_pow_left big 2)
  refine (Nat.mul_le_mul_left L (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le k)).trans ?_
  unfold L
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have span : t*k ≤ t^3 := (Nat.mul_le_mul_left _ room).trans_eq (pow_succ' t 2).symm
  exact (Nat.add_le_add_left span _).trans (power_add (by omega) (by decide) (by decide))

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
