import Vtlean.Finitary.GaussianEntropyDomination
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Gaussian entropy continuity for finite coupled vectors

The wide Gaussian envelope justifies differentiation under the entropy
integral. Actual integration by parts identifies its derivative, and the
proved Fisher–velocity bound and the mean value theorem give continuity.
-/
namespace Vtlean.Finitary
open MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

/-- Actual entropy differentiation under the integral for affine Gaussian
mixture centres, with all domination and integration-by-parts inputs proved. -/
theorem hasDerivAt_gaussianMixtureEntropy_interpolation
    (w : Ω → ℝ) (u v : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (s : ℝ) :
    HasDerivAt (fun t => gaussianMixtureEntropy w (gaussianInterpolationCentres u v t))
      (-(∫ x, ∑ j, gaussianMixtureFlux w (gaussianInterpolationCentres u v s) v x j *
        gaussianMixtureScore w (gaussianInterpolationCentres u v s) x j)) s := by
  obtain ⟨bound, hb, hbound⟩ := exists_gaussianInterpolation_entropyDerivative_bound w u v hw hs (|s| + 1)
  have ht (t : ℝ) (ht : t ∈ Metric.ball s 1) : |t| ≤ |s| + 1 := by
    have hd : |t - s| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using ht
    have htriangle : |t| ≤ |t - s| + |s| := by
      calc
        |t| = |(t - s) + s| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    linarith
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => gaussianMixtureDensity w (gaussianInterpolationCentres u v t) x *
      Real.log (gaussianMixtureDensity w (gaussianInterpolationCentres u v t) x))
    (F' := fun t x => (Real.log (gaussianMixtureDensity w (gaussianInterpolationCentres u v t) x) + 1) *
      (-∑ j, gaussianMixtureFluxDerivative w (gaussianInterpolationCentres u v t) v x j))
    (bound := bound) (Metric.ball_mem_nhds s (by norm_num : (0 : ℝ) < 1))
    (Filter.Eventually.of_forall (fun t =>
      (integrable_gaussianMixtureDensity_mul_log w (gaussianInterpolationCentres u v t) hw hs).aestronglyMeasurable))
    (integrable_gaussianMixtureDensity_mul_log w (gaussianInterpolationCentres u v s) hw hs)
    (integrable_gaussianInterpolation_entropyIntegrand_derivative w u v hw hs s).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x t htin => hbound t (ht t htin) x)) hb
    (Filter.Eventually.of_forall (fun x t _ => hasDerivAt_gaussianMixtureEntropy_integrand_interpolation w u v hw hs x t))
  have hn := h.2.neg
  rw [integral_gaussianInterpolation_entropyIntegrand_derivative_eq w u v hw hs s] at hn
  convert hn using 1 <;> rfl

/-- Gaussian-smoothed entropy varies at most by the displacement budget times
elapsed interpolation time, with the required square-root dimension constant. -/
theorem abs_gaussianMixtureEntropy_interpolation_sub_le
    (w : Ω → ℝ) (u v : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (s t : ℝ) :
    |gaussianMixtureEntropy w (gaussianInterpolationCentres u v t) -
      gaussianMixtureEntropy w (gaussianInterpolationCentres u v s)| ≤
        (Real.sqrt (∑ a, w a * ∑ j, v a j ^ 2) * Real.sqrt (Fintype.card ι)) * |t - s| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.univ) (x := s) (y := t)
    (fun r _ => (hasDerivAt_gaussianMixtureEntropy_interpolation w u v hw hs r).hasDerivWithinAt)
    (fun r _ => (by
      rw [norm_neg, Real.norm_eq_abs]
      exact abs_integral_le_integral_abs.trans
        (integral_abs_gaussianMixtureFlux_score_le w (gaussianInterpolationCentres u v r) v hw hs)))
    (convex_univ) (Set.mem_univ s) (Set.mem_univ t)
  simpa only [Real.norm_eq_abs] using h

/-- Entropy continuity for two arbitrary coupled finite vectors after adding
independent standard Gaussian noise, represented by their actual densities. -/
theorem abs_gaussianMixtureEntropy_sub_le
    (w : Ω → ℝ) (u z : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) :
    |gaussianMixtureEntropy w z - gaussianMixtureEntropy w u| ≤
      Real.sqrt (∑ a, w a * ∑ j, (z a j - u a j) ^ 2) * Real.sqrt (Fintype.card ι) := by
  let v := fun a j => z a j - u a j
  have h0 : gaussianInterpolationCentres u v 0 = u := by
    funext a j
    simp [gaussianInterpolationCentres]
  have h1 : gaussianInterpolationCentres u v 1 = z := by
    funext a j
    dsimp [gaussianInterpolationCentres, v]
    ring
  have h := abs_gaussianMixtureEntropy_interpolation_sub_le w u v hw hs 0 1
  rw [h0, h1] at h
  simpa only [sub_zero, abs_one, mul_one] using h

end Vtlean.Finitary
