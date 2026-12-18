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

set_option exponentiation.threshold 1200000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 600001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

variable {b₀ r₀ z w : ℕ}

def gapIndex (b : ℕ) := (b-6)/2
def gapGain (b : ℕ) := b+b+2-gapIndex b

theorem gap_index_fits (lo : 10000 < b₀) (hi : b₀ ≤ 45656) :
    20 ≤ gapIndex b₀ ∧ gapIndex b₀+2 ≤ 30000 ∧
    (gapIndex b₀+2)+(gapIndex b₀+2) < b₀-1 ∧
    b₀+b₀ ≤ gapGain b₀+((gapIndex b₀-3)+2) := by
  unfold gapGain gapIndex
  omega

theorem gap_cost (big : 600001 ≤ t) {d : ℕ} (dp : 0 < d)
    (lo : 10000 < b₀) (hi : b₀ ≤ 45656) (step : n ≤ rounds t (gapGain b₀)) :
    charges t (2*(d*t^(gapCharge (gapIndex b₀)))) n+20*d ≤ d*t^236960 := by
  apply charge_budget (z := gapGain b₀+200) big dp _ _ step
  all_goals simp only [gapGain, gapCharge, gapIndex]; omega

theorem gap_rank_slack {b e : ℕ} (top : b ≤ 45656)
    (rank : 236980+(gapIndex b+gapIndex b) ≤ e+1) : 150000+(b+b+300) < e := by
  unfold gapIndex at rank
  omega

theorem gap_accuracy (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (lo : 10000 < b₀) (hi : b₀ ≤ 45656)
    (none : GapAt t e (gapIndex b₀) ((relatives s₀ R)^gapSpan t q n) J) :
    64*(dR Q+1)*(dR E)⁻¹ ≤ invPower t (b₀+b₀+300) := by
  have rank := Ready.gap_rank scale p (gap_index_fits lo hi).2.1 none
  have hv : power t e ≤ dR E := Nat.cast_le.mpr scale.lower
  have sz : dR Q ≤ power t 150000 := Nat.cast_le.mpr
    (d.rank.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  exact score_precision_at (gap_rank_slack hi rank) big hv sz

end Sketch
end BGT.Gap.Power.Rotations
