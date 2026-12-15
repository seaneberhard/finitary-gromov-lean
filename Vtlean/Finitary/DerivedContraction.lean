import Vtlean.Finitary.SubgroupDerived
import Vtlean.Finitary.RepresentationCommutator
import Vtlean.Finitary.Bootstrap
import Mathlib.GroupTheory.Solvable

/-! # Quadratic contraction along the derived series -/

namespace Vtlean.Finitary

/-- The numerical envelope follows the genuine quadratic recurrence. -/
def derivedContraction (τ ν : ℝ) : ℕ → ℝ
  | 0 => τ
  | i + 1 => 2 * (derivedContraction τ ν i) ^ 2 + ν

theorem derivedContraction_nonneg {τ ν : ℝ} (hτ : 0 ≤ τ) (hν : 0 ≤ ν) (i : ℕ) :
    0 ≤ derivedContraction τ ν i := by
  cases i with
  | zero => exact hτ
  | succ i => simp only [derivedContraction]; positivity

/-- The existing scalar squaring theorem controls the constructed envelope. -/
theorem derivedContraction_bound {τ ν : ℝ} (hτ : 0 ≤ τ) (hν : 0 ≤ ν)
    (hνsmall : ν ≤ 0.0625) (i : ℕ) :
    derivedContraction τ ν i ≤ 0.25 * (4 * τ) ^ (2 ^ i) + 2 * ν :=
  squaring_bound (derivedContraction τ ν) ν (derivedContraction_nonneg hτ hν) hν hνsmall
    (fun _ => le_rfl) i

end Vtlean.Finitary
