/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SamplingBands

/-! The selected orders pay for both the number of tests and their variance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

set_option exponentiation.threshold 25000000
variable {t d : ℕ}

theorem moment_order_le (big : 6000001 ≤ t) (d : ℕ) :
    momentOrder t d ≤ t^1164730 :=
  Nat.pow_le_pow_right (by omega) (by have := powerLength_hi t d; omega)

theorem moment_order_base (big : 6000001 ≤ t) (d : ℕ) :
    t^65 ≤ momentOrder t d :=
  Nat.pow_le_pow_right (by omega) (by have := powerLength_lo t d; omega)

theorem spread_degree_sq (t d : ℕ) :
    (power t (spreadDegree t d))^2 = power t (powerLength t d+40) := by
  rw [sq,power_mul]
  unfold spreadDegree powerLength
  congr 1
  omega

theorem wide_fee (big : 6000001 ≤ t) {j : ℕ} (ord : j ≤ momentOrder t d) :
    j*t^(listOrder t d) ≤ t^1899939 := by
  refine (Nat.mul_le_mul_right _ ord).trans ?_
  unfold momentOrder listOrder
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by have := powerLength_hi t d; omega)

end Sketch
end BGT.Gap.Power.Rotations
