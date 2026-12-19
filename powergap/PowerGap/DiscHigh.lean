/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscTriangle

/-! The total error from ignoring high coefficients is controlled by a single geometric cutoff. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

theorem grid_estimate {f : ℕ → ℕ → ℂ} (b : ∀ i j, ‖f i j‖ ≤ 8)
    (l : ∑ k ∈ range N, ‖∑ i ∈ range (k+1), f i (k-i)‖ ≤ ε)
    (u : ‖z‖ ≤ 1) (d : (N:ℝ)^2*‖z‖^N ≤ tol) : ‖grid N f z‖ ≤ ε+8*tol := by
  let g (i j : ℕ) := if i+j<N then f i j*z^(i+j+1) else 0
  let r (i j : ℕ) := f i j*z^(i+j+1) - g i j
  have l' : ‖∑ i ∈ range N, ∑ j ∈ range N, g i j‖ ≤ ε := by
    unfold g
    rw [grid_low]
    refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans l)
    intro k _
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) u)
  have hi (i j : ℕ) : ‖r i j‖ ≤ 8*‖z‖^N := by
    unfold r g
    split
    · rw [sub_self,norm_zero]; positivity
    rw [sub_zero,norm_mul,norm_pow]
    exact mul_le_mul (b _ _) (pow_le_pow_of_le_one (norm_nonneg z) u (by omega))
      (by positivity) (by norm_num)
  have h : ‖∑ i ∈ range N, ∑ j ∈ range N, r i j‖ ≤ 8*tol := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun j _ => hi i j)).trans ?_)
    simp only [sum_const,card_range,nsmul_eq_mul]
    linarith only [d]
  have eq : grid N f z =
      (∑ i ∈ range N, ∑ j ∈ range N, g i j)+(∑ i ∈ range N, ∑ j ∈ range N, r i j) := by
    simp only [grid,r,sum_sub_distrib,add_sub_cancel]
  rw [eq]
  exact (norm_add_le _ _).trans (add_le_add l' h)

end Disc

end Sketch
end BGT.Gap.Power.Rotations
