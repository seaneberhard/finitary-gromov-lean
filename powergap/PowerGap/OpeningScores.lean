/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FirstAscent
public import PowerGap.RestartBudget
public import PowerGap.OpeningSafe

/-! The first ascent uses the common signed trace of all conjugates and a smaller number of steps. -/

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

theorem opening_fee {v : ℕ} (top : v ≤ 690016) (e : ℕ) (sharp : 2*v+1619999 ≤ e+34) :
    (openGain e v+42)*8000 ≤ (openGain e v+191)*7999 := by unfold openGain openIndex; omega

theorem opening_budget (big : 6000001 ≤ t) {d v : ℕ} (base : t^1619996 ≤ d)
    (low : openIndex e+2 ≤ v) (top : v ≤ 690016) (sharp : 2*v+1619999 ≤ e+34) (small : n ≤ rounds t (openGain e v)) :
    charges t (2*(d*t^(openPrice e v))) n+20*d ≤ d*t^1619799 := by
  have dp := (pow_pos (by omega : 0 < t) _).trans_le base
  have := openIndex_range e
  exact charge_budget big dp (by unfold openPrice; omega)
    (by unfold openPrice openGain; omega) small (opening_fee top e sharp)

end Sketch
end BGT.Gap.Power.Rotations
