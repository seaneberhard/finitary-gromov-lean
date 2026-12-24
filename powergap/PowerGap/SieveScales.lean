/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.EarlyCluster
public import PowerGap.FilterCard
public import PowerGap.JetSizes
public import PowerGap.PairBudget
public import PowerGap.TestCost

/-! Parameters of the first, short interval and the rank of its exceptional subspaces. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t d e n j i k m l r M L H a : ℕ}

def arcLength (t : ℕ) : ℕ := 2^(t^766391)
def arcThreshold (t e : ℕ) := invPower t ((e-((Rotations.splitAt e)+10))/2)
theorem arcLength_pos (t : ℕ) : 0 < arcLength t := pow_pos (by decide) _

theorem arcLength_cast (t : ℕ) : (arcLength t:ℝ) = tower t 766391 := by
  rw [arcLength,tower,Nat.cast_pow,Nat.cast_ofNat]

theorem arcThreshold_pos (big : 6000001 ≤ t) (e : ℕ) : 0 < arcThreshold t e :=
  invPower_pos big _

theorem arcThreshold_small (big : 6000001 ≤ t) (lo : 1512395 ≤ e) :
    arcThreshold t e ≤ 1/100 := by
    have room : Rotations.splitAt e ≤ e - 12 := by
      rw [Rotations.splitAt_eq]
      refine max_le (by omega) ((min_le_left _ _).trans ?_)
      omega
    exact (invPower_tiny big (by omega : 1 ≤ (e-(Rotations.splitAt e+10))/2)).trans (by norm_num)

end Sketch
end BGT.Gap.Power.Rotations
