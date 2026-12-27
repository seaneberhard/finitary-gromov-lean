/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontMomentWords

/-! Rescale the fourth moment argument at a base lying between two nearby powers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}


structure RootWindow (t u : ℕ) : Prop where
  big : 6000001 ≤ u
  low : t^2999 ≤ u^100
  high : u^4 ≤ t^120

theorem root_window (big : 120000000 ≤ t) :
    ∃ u, RootWindow t u := by
  have tp : 0 < t := by omega
  refine ⟨t^30,le_trans (by omega : 6000001 ≤ t) (Nat.le_self_pow (by decide) _),?_,?_⟩
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right tp (by decide)
  · rw [← pow_mul]

end Front
end BGT.Gap.Power.Rotations
