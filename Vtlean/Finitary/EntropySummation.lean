import Vtlean.HarmonicSumLog
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Harmonic summation of rank entropy increments

The entropy increments telescope exactly. The polar error is summed over its
actual interval, and the existing harmonic logarithm estimate is reused.
-/

namespace Vtlean.Finitary

open scoped BigOperators

/-- Sum the actual square-root time error using the upper integer endpoint. -/
theorem entropy_sqrt_error_sum_le {a b : ℕ} {D δ : ℝ}
    (hD : 0 ≤ D) (hδ : 0 ≤ δ) :
    (∑ n ∈ Finset.Ico a b, 2 * δ * Real.sqrt (3 * D * (n : ℝ))) ≤
      2 * δ * (b : ℝ) * Real.sqrt (3 * D * (b : ℝ)) := by
  have hs := Finset.sum_le_sum (s := Finset.Ico a b) (fun n hn =>
    mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (show (n : ℝ) ≤ (b : ℝ) by exact_mod_cast (Finset.mem_Ico.mp hn).2.le)
        (by positivity : 0 ≤ 3 * D))) (by positivity : 0 ≤ 2 * δ))
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico] at hs
  have hlen : ((b - a : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.sub_le b a
  have h := mul_le_mul_of_nonneg_right hlen
    (by positivity : 0 ≤ 2 * δ * Real.sqrt (3 * D * (b : ℝ)))
  exact hs.trans (by nlinarith)

/-- Actual scalar increments with a harmonic main term telescope to a
logarithmic entropy gain. Empty intervals are included. -/
theorem entropy_log_gain_of_rank_increments (h : ℕ → ℝ) {a b : ℕ}
    (hab : a ≤ b) {C D δ : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hinc : ∀ n ∈ Finset.Ico a b,
      C / ((n : ℝ) + 1) - 2 * δ * Real.sqrt (3 * D * (n : ℝ)) ≤ h (n + 1) - h n) :
    C * (Real.log ((b : ℝ) + 1) - Real.log ((a : ℝ) + 1)) -
      2 * δ * (b : ℝ) * Real.sqrt (3 * D * (b : ℝ)) ≤ h b - h a := by
  have hs := Finset.sum_le_sum (s := Finset.Ico a b) hinc
  rw [Finset.sum_Ico_sub h hab, Finset.sum_sub_distrib] at hs
  have he := entropy_sqrt_error_sum_le (a := a) (b := b) hD hδ
  have hh := mul_le_mul_of_nonneg_left (Vtlean.harmonic_shifted_ge_log_diff a b hab) hC
  rw [Finset.mul_sum] at hh
  simp only [mul_one_div] at hh
  linarith

/-- A lower bound at the starting time converts the telescoped gain to a
lower bound above the Gaussian reference entropy. -/
theorem entropy_above_reference_of_rank_increments (h : ℕ → ℝ) {a b : ℕ}
    (hab : a ≤ b) {C D δ h₀ : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hstart : h₀ ≤ h a)
    (hinc : ∀ n ∈ Finset.Ico a b,
      C / ((n : ℝ) + 1) - 2 * δ * Real.sqrt (3 * D * (n : ℝ)) ≤ h (n + 1) - h n) :
    C * (Real.log ((b : ℝ) + 1) - Real.log ((a : ℝ) + 1)) -
      2 * δ * (b : ℝ) * Real.sqrt (3 * D * (b : ℝ)) ≤ h b - h₀ := by
  have hsum := entropy_log_gain_of_rank_increments h hab hC hD hδ hinc
  linarith

end Vtlean.Finitary
