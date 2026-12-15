import Vtlean.Finitary.WordBallTransport
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Word-ball inclusions under a change of generators -/

namespace Vtlean.Finitary

variable {G : Type*} [Group G] [DecidableEq G]

/-- A real metric budget gives the exact floored word-ball inclusion. -/
theorem wordBall_floor_subset_of_metric_budget {S B : Finset G} {L : ℕ} {r t : ℝ}
    (hcover : S ⊆ wordBall B L) (hr : 0 ≤ r) (hbudget : (L : ℝ) * r ≤ t) :
    wordBall S ⌊r⌋₊ ⊆ wordBall B ⌊t⌋₊ := by
  apply (wordBall_subset_scaled hcover _).trans
  apply wordBall_mono
  apply Nat.le_floor
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left (Nat.floor_le hr) (Nat.cast_nonneg L)).trans hbudget

/-- Exponential real radii add under a change of generators, with all floors. -/
theorem wordBall_rpow_change_generators {S T : Finset G} {R a b : ℝ}
    (hR : 0 < R) (hT : T ⊆ wordBall S ⌊R ^ a⌋₊) :
    wordBall T ⌊R ^ b⌋₊ ⊆ wordBall S ⌊R ^ (a + b)⌋₊ := by
  apply wordBall_floor_subset_of_metric_budget hT (Real.rpow_nonneg hR.le _) ?_
  calc
    _ ≤ R ^ a * R ^ b := mul_le_mul_of_nonneg_right
      (Nat.floor_le (Real.rpow_nonneg hR.le _)) (Real.rpow_nonneg hR.le _)
    _ = _ := (Real.rpow_add hR _ _).symm

end Vtlean.Finitary
