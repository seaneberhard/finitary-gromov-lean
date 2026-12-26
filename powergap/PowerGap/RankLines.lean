/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RankSchedule

/-! Uniform linear bounds on the changing rank at a selected block. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

theorem rank_lines {t d : ℕ} (h : 1506596 ≤ Nat.log t d) :
    splitSize t d + 2047 ≤ Nat.log t d ∧
    2 * splitSize t d ≤ Nat.log t d + 1505699 := by
  unfold splitSize Rotations.splitAt
  generalize Nat.log t d = e at h ⊢
  split <;> omega

theorem rank_alternative (t d : ℕ) :
    2 * splitSize t d ≤ Nat.log t d + 1503599 ∨ 2400000 ≤ Nat.log t d ∨ Nat.log t d < 1506596 := by
  unfold splitSize
  rw [splitAt_eq]
  omega

end Sketch
end BGT.Gap.Power.Rotations
