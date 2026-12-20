/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TierRange
public import PowerGap.GramCutoff

/-! Every step in the induction on the order exponent stays within the sampling budget. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {β : ℝ}
set_option exponentiation.threshold 1200000
variable {t d j k l m a u : ℕ}

variable {N : ℕ}

theorem tier_ranges (big : 600001 ≤ t) (y : t^206397 ≤ d)
    (ok : N ≤ powerLength t d+20) :
    TierRange N (listOrder t d) (Nat.log t d) (N/2) (splitSize t d) := by
  have h := Nat.le_log_of_pow_le (by omega : 1 < t) y
  unfold listOrder powerLength at *
  unfold splitSize Rotations.splitAt
  split <;> constructor <;> omega

theorem tier_room (big : 600001 ≤ t) (y : t^206397 ≤ d)
    (ok : N ≤ powerLength t d+20) :
    t^((splitSize t d)+N/2+50) ≤ d := by
  have h := Nat.le_log_of_pow_le (by omega : 1 < t) y
  have p := (pow_pos (by omega : 0 < t) _).trans_le y
  refine (Nat.pow_le_pow_right (by omega : 0 < t) ?_).trans (Nat.pow_log_le_self t p.ne')
  unfold powerLength at ok
  unfold splitSize Rotations.splitAt
  split <;> omega

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
