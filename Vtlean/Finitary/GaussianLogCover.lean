import Vtlean.Finitary.GaussianVarianceCover

/-! # The logarithmic Gaussian covering bound

Optimizing the reference variance gives the dimension-sensitive term
`D/2 * log (1 + r²/D)`. The zero-dimensional case is included explicitly.
-/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {ι Ω Κ : Type*} [Fintype ι] [Fintype Ω] [Fintype Κ]

theorem gaussianMixtureEntropy_log_finite_cover [Nonempty Κ]
    (w : Ω → ℝ) (u : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (v : Κ → ι → ℝ) (label : Ω → Κ) (r : ℝ)
    (hr : ∀ a, ∑ j, (u a j - v (label a) j) ^ 2 ≤ r ^ 2) :
    gaussianMixtureEntropy w u ≤ (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) +
      Real.log (Fintype.card Κ) +
      (Fintype.card ι : ℝ) / 2 * Real.log (1 + r ^ 2 / Fintype.card ι) := by
  classical
  by_cases hD : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hD
    have hf (x : ι → ℝ) : gaussianMixtureDensity w u x = 1 := by
      simp [gaussianMixtureDensity, coordinateGaussianDensity, hs]
    have he : gaussianMixtureEntropy w u = 0 := by
      simp [gaussianMixtureEntropy, hf]
    rw [he]
    simpa [hD] using Real.log_nonneg (show (1 : ℝ) ≤ Fintype.card Κ by
      exact_mod_cast Fintype.card_pos)
  · have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Nat.pos_of_ne_zero hD
    let s : NNReal := ⟨1 + r ^ 2 / Fintype.card ι, by positivity⟩
    have hsval : (s : ℝ) = 1 + r ^ 2 / Fintype.card ι := rfl
    have hs' : (0 : ℝ) < s := by rw [hsval]; positivity
    have hs0 : s ≠ 0 := by exact_mod_cast hs'.ne'
    have h := gaussianMixtureEntropy_variance_finite_cover s hs0 w u hw hs v label r hr
    have hfrac : ((Fintype.card ι : ℝ) + r ^ 2) / (2 * s) = (Fintype.card ι : ℝ) / 2 := by
      rw [hsval]
      rw [div_eq_iff (show (2 * (1 + r ^ 2 / (Fintype.card ι : ℝ))) ≠ 0 by positivity)]
      field_simp
    rw [hfrac, Real.log_mul (by positivity : (2 * Real.pi : ℝ) ≠ 0) hs'.ne'] at h
    change gaussianMixtureEntropy w u ≤ _
    rw [hsval] at h
    linarith

/-- The dimension-sensitive term is at most the dimension-free quadratic one. -/
theorem gaussian_log_radius_le_half_sq (D : ℕ) (r : ℝ) :
    (D : ℝ) / 2 * Real.log (1 + r ^ 2 / D) ≤ r ^ 2 / 2 := by
  by_cases hD : D = 0
  · simp only [hD, Nat.cast_zero, zero_div, zero_mul]
    positivity
  · have hd : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (show 0 < 1 + r ^ 2 / D by positivity))
      (show 0 ≤ (D : ℝ) / 2 by positivity)
    have he : (D : ℝ) / 2 * ((1 + r ^ 2 / D) - 1) = r ^ 2 / 2 := by
      field_simp
      ring
    rwa [he] at h

/-- Covers without an assignment give both sharp upper bounds and the
Gaussian lower bound, in every finite dimension. -/
theorem gaussianMixtureEntropy_of_log_cover [Nonempty Κ]
    (w : Ω → ℝ) (u : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (v : Κ → ι → ℝ) (r : ℝ)
    (hcover : ∀ a, ∃ b, ∑ j, (u a j - v b j) ^ 2 ≤ r ^ 2) :
    0 ≤ gaussianMixtureEntropy w u - (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) ∧
    gaussianMixtureEntropy w u - (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) ≤
      Real.log (Fintype.card Κ) +
      (Fintype.card ι : ℝ) / 2 * Real.log (1 + r ^ 2 / Fintype.card ι) ∧
    Real.log (Fintype.card Κ) +
      (Fintype.card ι : ℝ) / 2 * Real.log (1 + r ^ 2 / Fintype.card ι) ≤
      Real.log (Fintype.card Κ) + r ^ 2 / 2 := by
  classical
  choose label hl using hcover
  have hlo := gaussianMixtureEntropy_ge_gaussian_explicit w u hw hs
  have hhi := gaussianMixtureEntropy_log_finite_cover w u hw hs v label r hl
  have hquad := gaussian_log_radius_le_half_sq (Fintype.card ι) r
  constructor
  · linarith
  constructor <;> linarith

end Vtlean.Finitary
