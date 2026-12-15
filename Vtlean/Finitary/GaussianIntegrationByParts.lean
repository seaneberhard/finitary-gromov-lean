import Vtlean.Finitary.GaussianEntropyIntegrability
import Vtlean.Finitary.CoordinateIntegrationByParts

/-! # Integration by parts for the actual Gaussian interpolation flux

The logarithmic moment and posterior L² estimates discharge all integrability
conditions. Coordinate splitting and Fubini then yield the multivariate
identity, with no assumed boundary decay or derivative-integral interchange.
-/
namespace Vtlean.Finitary
open MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

/-- Each coordinate of the actual Gaussian score belongs to L² under the law. -/
theorem memLp_gaussianMixtureScore_coordinate (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (j : ι) :
    MemLp (fun x => gaussianMixtureScore w u x j) 2 (gaussianMixtureMeasure w u) := by
  apply (memLp_two_iff_integrable_sq
    (continuous_gaussianMixtureScore w u hw hs j).aestronglyMeasurable).mpr
  rw [gaussianMixtureMeasure, integrable_withDensity_iff_integrable_smul'
    (continuous_gaussianMixtureDensity w u).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simpa only [ENNReal.toReal_ofReal (gaussianMixtureDensity_pos w u hw hs _).le,
    smul_eq_mul, mul_comm] using integrable_gaussianMixtureScore_sq_mul_density w u hw hs j

/-- A single coordinate flux–score product is integrable against volume. -/
theorem integrable_gaussianMixtureFlux_score_coordinate
    (w : Ω → ℝ) (u v : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (j : ι) :
    Integrable (fun x => gaussianMixtureFlux w u v x j * gaussianMixtureScore w u x j) := by
  have h := (memLp_gaussianMixtureVelocity_coordinate w u v hw hs j).integrable_mul
    (memLp_gaussianMixtureScore_coordinate w u hw hs j)
  rw [gaussianMixtureMeasure, integrable_withDensity_iff_integrable_smul'
    (continuous_gaussianMixtureDensity w u).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at h
  simp only [ENNReal.toReal_ofReal (gaussianMixtureDensity_pos w u hw hs _).le, smul_eq_mul] at h
  apply h.congr
  apply Filter.Eventually.of_forall
  intro x
  change gaussianMixtureDensity w u x * (gaussianMixtureVelocity w u v x j *
    gaussianMixtureScore w u x j) = _
  rw [← mul_assoc, gaussianMixtureDensity_mul_velocity w u v hw hs]

/-- Gaussian flux integration by parts for an actual coordinate derivative. -/
theorem integral_gaussianMixtureFlux_score_coordinate_eq_neg
    (w : Ω → ℝ) (u v : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (j : ι) :
    (∫ x, gaussianMixtureFlux w u v x j * gaussianMixtureScore w u x j) =
      -(∫ x, gaussianMixtureFluxDerivative w u v x j * Real.log (gaussianMixtureDensity w u x)) := by
  classical
  exact integral_mul_coordinate_deriv_eq_neg j
    (fun x => gaussianMixtureFlux w u v x j)
    (fun x => Real.log (gaussianMixtureDensity w u x))
    (fun x => gaussianMixtureFluxDerivative w u v x j)
    (fun x => gaussianMixtureScore w u x j)
    (fun x => hasDerivAt_gaussianMixtureFlux_update w u v x j)
    (fun x => hasDerivAt_log_gaussianMixtureDensity_update w u hw hs x j)
    (integrable_gaussianMixtureFlux_score_coordinate w u v hw hs j)
    (integrable_gaussianMixtureFluxDerivative_mul_log w u v hw hs j)
    (integrable_gaussianMixtureFlux_mul_log w u v hw hs j)

/-- Spatial integration of the pointwise entropy-integrand derivative equals
flux paired with score. This does not assume differentiation under the integral. -/
theorem integral_gaussianInterpolation_entropyIntegrand_derivative_eq
    (w : Ω → ℝ) (u v : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (s : ℝ) :
    (∫ x, (Real.log (gaussianMixtureDensity w (gaussianInterpolationCentres u v s) x) + 1) *
      (-∑ j, gaussianMixtureFluxDerivative w (gaussianInterpolationCentres u v s) v x j)) =
    ∫ x, ∑ j, gaussianMixtureFlux w (gaussianInterpolationCentres u v s) v x j *
      gaussianMixtureScore w (gaussianInterpolationCentres u v s) x j := by
  let us := gaussianInterpolationCentres u v s
  have hdlog := integrable_finsetSum Finset.univ (fun j _ =>
    integrable_gaussianMixtureFluxDerivative_mul_log w us v hw hs j)
  have hneg : Integrable (fun x => -(∑ j, gaussianMixtureFluxDerivative w us v x j *
      Real.log (gaussianMixtureDensity w us x))) := hdlog.neg
  have hdm : Integrable (fun x => -∑ j, gaussianMixtureFluxDerivative w us v x j) :=
    (gaussianInterpolation_timeDerivative_mass w u v s).1
  have heq (x : ι → ℝ) :
      (Real.log (gaussianMixtureDensity w us x) + 1) *
        (-∑ j, gaussianMixtureFluxDerivative w us v x j) =
      -(∑ j, gaussianMixtureFluxDerivative w us v x j * Real.log (gaussianMixtureDensity w us x)) +
        (-∑ j, gaussianMixtureFluxDerivative w us v x j) := by
    rw [add_mul, one_mul, mul_neg, Finset.mul_sum]
    simp only [mul_comm]
  change (∫ x, (Real.log (gaussianMixtureDensity w us x) + 1) *
      (-∑ j, gaussianMixtureFluxDerivative w us v x j)) = _
  simp_rw [heq]
  rw [integral_add hneg hdm, integral_neg,
    (gaussianInterpolation_timeDerivative_mass w u v s).2, add_zero,
    integral_finsetSum _ (fun j _ => integrable_gaussianMixtureFluxDerivative_mul_log w us v hw hs j),
    integral_finsetSum _ (fun j _ => integrable_gaussianMixtureFlux_score_coordinate w us v hw hs j)]
  simp_rw [integral_gaussianMixtureFlux_score_coordinate_eq_neg w us v hw hs, Finset.sum_neg_distrib]

/-- The spatial integral of the actual pointwise entropy derivative has the
uniform dimension–displacement bound required by entropy continuity. -/
theorem abs_integral_gaussianInterpolation_entropyIntegrand_derivative_le
    (w : Ω → ℝ) (u v : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (s : ℝ) :
    |∫ x, (Real.log (gaussianMixtureDensity w (gaussianInterpolationCentres u v s) x) + 1) *
      (-∑ j, gaussianMixtureFluxDerivative w (gaussianInterpolationCentres u v s) v x j)| ≤
        Real.sqrt (∑ a, w a * ∑ j, v a j ^ 2) * Real.sqrt (Fintype.card ι) := by
  rw [integral_gaussianInterpolation_entropyIntegrand_derivative_eq w u v hw hs s]
  exact abs_integral_le_integral_abs.trans
    (integral_abs_gaussianMixtureFlux_score_le w (gaussianInterpolationCentres u v s) v hw hs)

end Vtlean.Finitary
