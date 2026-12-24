/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RankLines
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
set_option exponentiation.threshold 25000000
variable {t d j k l m a u : ℕ}

variable {N : ℕ}

theorem tier_ranges (big : 6000001 ≤ t) (y : t^1512396 ≤ d)
    (ok : N ≤ powerLength t d+20) :
    TierRange N (listOrder t d) (Nat.log t d) (N/2) (splitSize t d) := by
  have h := Nat.le_log_of_pow_le (by omega : 1 < t) y
  have a := powerLength_hi t d
  have b : powerLength t d ≤ max 3400 (Nat.log t d - 1509599) := by
    unfold powerLength
    omega
  unfold listOrder
  obtain ⟨s₁,s₂⟩ := rank_lines h
  have alt := rank_alternative t d
  have lo := splitSize_lo t d
  generalize powerLength t d = L at a b ok ⊢
  generalize splitSize t d = r at lo s₁ s₂ alt ⊢
  generalize Nat.log t d = e at h s₁ s₂ b alt ⊢
  constructor <;> omega

theorem tier_room (big : 6000001 ≤ t) (y : t^1512396 ≤ d)
    (ok : N ≤ powerLength t d+20) :
    t^((splitSize t d)+N/2+50) ≤ d := by
  have h := Nat.le_log_of_pow_le (by omega : 1 < t) y
  have p := (pow_pos (by omega : 0 < t) _).trans_le y
  refine (Nat.pow_le_pow_right (by omega : 0 < t) ?_).trans (Nat.pow_log_le_self t p.ne')
  unfold powerLength at ok
  obtain ⟨s₁,s₂⟩ := rank_lines h
  have alt := rank_alternative t d
  have lo := splitSize_lo t d
  omega

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
