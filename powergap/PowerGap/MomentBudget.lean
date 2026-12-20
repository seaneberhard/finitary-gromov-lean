/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PairMove

/-! Conversion between powers of the tensor error scales. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t i h q n m : ℕ} {ε : ℝ}

theorem tensor_power (big : 6000001 ≤ t) {a b c : ℕ}
    (dim : q ≤ t^b) (le : a+b ≤ c) : (tower t a)^q ≤ tower t c := by
  refine (pow_le_pow_right₀ (tower_one _ _) dim).trans ?_
  unfold tower
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by omega) le)

end Sketch
end BGT.Gap.Power.Rotations
