/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PairSample

/-! A common factor of the actual block dimension occurs in both records and in the lower bound for the number of labels. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

/-- Pay separately for the probes and the columns left over. Both charges
contain the actual dimension, so it cancels before we use an upper bound. -/
theorem scaled_joint {d a b c : ℕ} (dp : 0 < d) (room : a+b < c) :
    d*a + b*d < d*c := by
  rw [mul_comm b,← Nat.mul_add]
  exact Nat.mul_lt_mul_of_pos_left room dp

end Sketch
end BGT.Gap.Power.Rotations
