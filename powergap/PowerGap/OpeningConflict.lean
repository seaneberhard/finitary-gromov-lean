/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OpeningSafe
public import PowerGap.GapConflict

/-! A successful first ascent violates the proposed gap in the trace spectrum. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 25000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

theorem opening_wide_twelve (big : 6000001 ≤ t) (q : ℕ) (step : j ≤ t^1101502) :
    12*orbitLength t q j ≤ openingSpan t q := by
  have a : 6 ≤ openingPowers t :=
    le_trans (by omega : 6 ≤ t) (Nat.le_self_pow (by decide : 1100363 ≠ 0) _)
  have b := a.trans (Nat.le_mul_of_pos_right _
    (Nat.mul_pos (by decide : 0 < 2) (arcLength_pos t)))
  rw [show 12*orbitLength t q j = 2*orbitLength t q j*6 by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (length_mono t q step)) b

theorem opening_conflict (big : 6000001 ≤ t)
    (rank : 1899979+(openIndex e+openIndex e) ≤ e+1)
    (one : 1 ∈ D) (step : j ≤ t^1101502)
    (none : NoStart t e (D^openingSpan t q) J)
    (good : HigherStart t (openIndex e-3) J (D^(6*orbitLength t q j))) : False :=
  gap_conflict big rank (by unfold openIndex openDim at *; omega) one step (by have := openIndex_range e; omega) none good

end Sketch
end BGT.Gap.Power.Rotations
