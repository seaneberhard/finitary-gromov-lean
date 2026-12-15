import Vtlean.Finitary.GaussianEntropy

/-! # A unit-Gaussian comparison for the entropy upper bound

The scalar inequality `log t ≤ t - 1` bounds entropy by cross entropy.
An explicit shifted second moment then gives the half-mean-square bound,
which is sufficient for the final one-ball covering estimate.
-/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

theorem integrable_gaussianMixtureDensity_mul_log_coordinate (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (v : ι → ℝ) :
    Integrable (fun x => gaussianMixtureDensity w u x * Real.log (coordinateGaussianDensity v x)) := by
  have h := integrable_log_coordinateGaussianDensity w u hw hs v
  rw [gaussianMixtureMeasure, integrable_withDensity_iff_integrable_smul'
    (continuous_gaussianMixtureDensity w u).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at h
  simpa only [ENNReal.toReal_ofReal (gaussianMixtureDensity_pos w u hw hs _).le, smul_eq_mul] using h

/-- Gibbs' entropy comparison, with all integrability obligations discharged. -/
theorem gaussianMixtureEntropy_le_crossEntropy (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (v : ι → ℝ) :
    gaussianMixtureEntropy w u ≤
      -(∫ x, gaussianMixtureDensity w u x * Real.log (coordinateGaussianDensity v x)) := by
  have hp (x : ι → ℝ) :
      gaussianMixtureDensity w u x * Real.log (coordinateGaussianDensity v x) -
        gaussianMixtureDensity w u x * Real.log (gaussianMixtureDensity w u x) ≤
      coordinateGaussianDensity v x - gaussianMixtureDensity w u x := by
    have hf := gaussianMixtureDensity_pos w u hw hs x
    have hg := coordinateGaussianDensity_pos v x
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hg hf)) hf.le
    rw [Real.log_div hg.ne' hf.ne'] at h
    have heq : gaussianMixtureDensity w u x *
        (coordinateGaussianDensity v x / gaussianMixtureDensity w u x - 1) =
        coordinateGaussianDensity v x - gaussianMixtureDensity w u x := by
      field_simp
    rw [heq] at h
    nlinarith
  have h := integral_mono
    ((integrable_gaussianMixtureDensity_mul_log_coordinate w u hw hs v).sub
      (integrable_gaussianMixtureDensity_mul_log w u hw hs))
    ((integrable_coordinateGaussianDensity v).sub (integrable_gaussianMixtureDensity w u)) hp
  simp only [Pi.sub_apply] at h
  rw [integral_sub (integrable_gaussianMixtureDensity_mul_log_coordinate w u hw hs v)
      (integrable_gaussianMixtureDensity_mul_log w u hw hs),
    integral_sub (integrable_coordinateGaussianDensity v) (integrable_gaussianMixtureDensity w u),
    integral_coordinateGaussianDensity, integral_gaussianMixtureDensity, hs] at h
  unfold gaussianMixtureEntropy
  linarith

theorem integral_gaussianPDFReal_shifted_sq (u c : ℝ) :
    ∫ x, gaussianPDFReal u 1 x * (x - c) ^ 2 = 1 + (u - c) ^ 2 := by
  have h := variance_eq_sub (memLp_id_gaussianReal (μ := u - c) (v := 1) 2)
  rw [variance_id_gaussianReal] at h
  change (1 : ℝ) = (∫ x, x ^ 2 ∂gaussianReal (u - c) 1) -
    (∫ x, x ∂gaussianReal (u - c) 1) ^ 2 at h
  rw [integral_id_gaussianReal] at h
  have hm : (∫ x, (x - c) ^ 2 ∂gaussianReal u 1) =
      ∫ x, x ^ 2 ∂gaussianReal (u - c) 1 := by
    rw [← gaussianReal_map_sub_const (μ := u) (v := 1) c,
      integral_map (by fun_prop) (by fun_prop)]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at hm
  simp only [smul_eq_mul] at hm
  linarith

theorem integral_coordinateGaussianDensity_shifted_sq (u : ι → ℝ) (j : ι) (c : ℝ) :
    ∫ x, coordinateGaussianDensity u x * (x j - c) ^ 2 = 1 + (u j - c) ^ 2 := by
  classical
  simp_rw [coordinateGaussianDensity_mul_coordinate u _ j (fun y => (y - c) ^ 2)]
  rw [integral_fintype_prod_volume_eq_prod
    (fun i y => gaussianPDFReal (u i) 1 y * (if i = j then (y - c) ^ 2 else 1))]
  have heq (i : ι) : (∫ y, gaussianPDFReal (u i) 1 y * (if i = j then (y - c) ^ 2 else 1)) =
      if i = j then 1 + (u j - c) ^ 2 else 1 := by
    by_cases hi : i = j
    · subst i
      simpa using integral_gaussianPDFReal_shifted_sq (u j) c
    · simp [hi, integral_gaussianPDFReal_eq_one _ one_ne_zero]
  simp_rw [heq]
  simp

theorem integral_gaussianMixtureDensity_shifted_sq (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hs : ∑ a, w a = 1) (j : ι) (c : ℝ) :
    ∫ x, gaussianMixtureDensity w u x * (x j - c) ^ 2 = 1 + ∑ a, w a * (u a j - c) ^ 2 := by
  unfold gaussianMixtureDensity
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun a _ =>
    (integrable_coordinateGaussianDensity_shifted_sq (u a) j c).const_mul (w a))]
  simp_rw [integral_const_mul, integral_coordinateGaussianDensity_shifted_sq,
    mul_add, mul_one, Finset.sum_add_distrib]
  rw [hs]

/-- Cross entropy relative to a unit Gaussian about `v` is exactly its
entropy plus half the mean squared distance of the mixture centres from `v`. -/
theorem integral_gaussianMixtureDensity_mul_log_coordinate (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hs : ∑ a, w a = 1) (v : ι → ℝ) :
    ∫ x, gaussianMixtureDensity w u x * Real.log (coordinateGaussianDensity v x) =
      (Fintype.card ι : ℝ) * (Real.log (Real.sqrt (2 * Real.pi))⁻¹ - 1 / 2) -
        (1 / 2 : ℝ) * ∑ a, w a * ∑ j, (u a j - v j) ^ 2 := by
  conv_lhs => simp only [log_coordinateGaussianDensity, Finset.mul_sum, mul_sub, ← mul_div_assoc]
  rw [integral_finsetSum (f := fun j x => gaussianMixtureDensity w u x *
    Real.log (Real.sqrt (2 * Real.pi))⁻¹ - gaussianMixtureDensity w u x * (x j - v j) ^ 2 / 2) _
    (fun j _ => ((integrable_gaussianMixtureDensity w u).mul_const _).sub
      ((integrable_gaussianMixtureDensity_shifted_sq w u j (v j)).div_const 2))]
  simp only [integral_sub ((integrable_gaussianMixtureDensity w u).mul_const _)
      ((integrable_gaussianMixtureDensity_shifted_sq w u _ _).div_const 2),
    integral_mul_const, integral_div, integral_gaussianMixtureDensity,
    integral_gaussianMixtureDensity_shifted_sq w u hs, hs, one_mul,
    Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset Ω))]
  simp_rw [← Finset.mul_sum]
  ring

/-- The mean-square entropy upper bound needed for one covering ball. -/
theorem gaussianMixtureEntropy_le_gaussian_add_half_mean_sq (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (v : ι → ℝ) :
    gaussianMixtureEntropy w u ≤
      (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) +
        (1 / 2 : ℝ) * ∑ a, w a * ∑ j, (u a j - v j) ^ 2 := by
  have h := gaussianMixtureEntropy_le_crossEntropy w u hw hs v
  rw [integral_gaussianMixtureDensity_mul_log_coordinate w u hs v,
    Real.log_inv, Real.log_sqrt (by positivity)] at h
  linarith

/-- If every centre lies in one Euclidean ball, smoothing increases entropy
by at most half the squared radius. -/
theorem gaussianMixtureEntropy_one_ball (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (v : ι → ℝ) (r : ℝ)
    (hr : ∀ a, ∑ j, (u a j - v j) ^ 2 ≤ r ^ 2) :
    gaussianMixtureEntropy w u ≤
      (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) + r ^ 2 / 2 := by
  have h := gaussianMixtureEntropy_le_gaussian_add_half_mean_sq w u hw hs v
  have hb : ∑ a, w a * ∑ j, (u a j - v j) ^ 2 ≤ r ^ 2 := by
    calc
      _ ≤ ∑ a, w a * r ^ 2 := Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hr a) (hw a))
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
  linarith

end Vtlean.Finitary
