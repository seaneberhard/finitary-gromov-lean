/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OpeningWindow

/-! Successive preliminary intervals with enough word length between them to test and rebalance a relative word. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
set_option exponentiation.threshold 25000000

variable {t q j : ℕ}

def nextOpening (t n : ℕ) := n+2*t^793501

theorem middle_room {n : ℕ} (big : 6000001 ≤ t) (q : ℕ) (step : j < n+t^793501) :
    6*orbitLength t q j * testedLength t ≤ orbitLength t q (nextOpening t n) := by
  have a : testedLength t ≤ 2^(t^20200) := by
    simpa only [orbitLength,mul_zero,zero_add,mul_one] using tested_fit big 0 0
  have b : t^20200 ≤ t^793501 := Nat.pow_le_pow_right (by omega) (by decide)
  have c : 3+(5*j+t^20200)+t^20200 ≤ 5*nextOpening t n+t^20200 := by unfold nextOpening; omega
  unfold orbitLength
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 6 ≤ 2^3)) a).trans ?_
  rw [← mul_assoc,mul_right_comm _ (q+1),← pow_add,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) c)

theorem first_short {n : ℕ} (q : ℕ) (step : j < n+t^793501)
    (fit : n+t^793501 ≤ t^793502) :
    6*orbitLength t q j ≤ 2*orbitLength t q (t^793502) := by
  have r := length_mono t q (show j+1 ≤ t^793502 by omega)
  rw [orbit_succ] at r
  omega

end Sketch
end BGT.Gap.Power.Rotations
