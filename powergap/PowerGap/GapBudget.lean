/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GapWindow
public import PowerGap.RestartBudget
public import PowerGap.ScoreIteration

/-! A trace exponent governs the cost of the comparison, the number of conditioning steps and the accuracy of the score calculation. -/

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

variable {b₀ r₀ z w : ℕ}

def gapIndex (b : ℕ) := (b-6)/2
def gapGain (b : ℕ) := b+b+2-gapIndex b

theorem gap_index_fits (lo : 50 < b₀) (hi : b₀ ≤ 623116) :
    20 ≤ gapIndex b₀ ∧ gapIndex b₀+2 ≤ 311557 ∧
    (gapIndex b₀+2)+(gapIndex b₀+2) < b₀-1 ∧
    b₀+b₀ ≤ gapGain b₀+((gapIndex b₀-3)+2) := by
  unfold gapGain gapIndex
  omega

theorem observed_gap_cost (s : ℕ) (big : 6000001 ≤ t) {d : ℕ} (dp : 0 < d)
    (lo : 50 < b₀) (hi : b₀ ≤ 623116) (step : n ≤ rounds t (gapGain b₀)) :
    charges t (2*(d*t^(gapCharge (gapIndex b₀)+s))) n+20*d ≤ d*t^(1512209+s) := by
  apply charge_budget (z := gapGain b₀+200) big dp _ _ step
  all_goals simp only [gapGain, gapCharge, gapIndex]; omega

end Sketch
end BGT.Gap.Power.Rotations
