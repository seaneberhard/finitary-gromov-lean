import Vtlean.Finitary.PMFGaussian
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Product Gaussian law of the coordinate density -/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- The coordinate density is the law of independent unit-variance Gaussians. -/
theorem coordinateGaussianDensity_withDensity (u : ι → ℝ) :
    volume.withDensity (fun x => ENNReal.ofReal (coordinateGaussianDensity u x)) =
      Measure.pi (fun i => gaussianReal (u i) 1) := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_coordinateGaussianDensity u).integrableOn
      (Filter.Eventually.of_forall (fun x => (coordinateGaussianDensity_pos u x).le))]
  simp_rw [gaussianReal_apply_eq_integral _ one_ne_zero]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ =>
    integral_nonneg (fun x => gaussianPDFReal_nonneg (u i) 1 x))]
  congr 1
  change (∫ x, ∏ i, gaussianPDFReal (u i) 1 (x i)
    ∂(Measure.pi (fun _ : ι => (volume : Measure ℝ))).restrict (Set.univ.pi s)) = _
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]

/-- Integrating against the coordinate density is expectation under the product law. -/
theorem integral_coordinateGaussianLaw (u : ι → ℝ) (f : (ι → ℝ) → ℝ) :
    (∫ x, f x ∂Measure.pi (fun i => gaussianReal (u i) 1)) =
      ∫ x, coordinateGaussianDensity u x * f x := by
  rw [← coordinateGaussianDensity_withDensity]
  rw [integral_withDensity_eq_integral_toReal_smul]
  · simp only [ENNReal.toReal_ofReal (coordinateGaussianDensity_pos u _).le, smul_eq_mul]
  · exact (continuous_coordinateGaussianDensity u).measurable.ennreal_ofReal
  · exact Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)

/-- The zero-centred coordinate density transports to the standard Euclidean Gaussian. -/
theorem coordinateGaussianDensity_map_stdGaussian :
    (volume.withDensity (fun x : ι → ℝ =>
      ENNReal.ofReal (coordinateGaussianDensity 0 x))).map (WithLp.toLp 2) =
        stdGaussian (EuclideanSpace ℝ ι) := by
  rw [coordinateGaussianDensity_withDensity]
  exact map_pi_eq_stdGaussian

/-- A finite-PMF mixture is the corresponding mixture of product Gaussian laws. -/
theorem integral_finitePMFGaussianMeasure_productLaw
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (hp : p.support.Finite) (u : α → ι → ℝ) (f : (ι → ℝ) → ℝ)
    (hf : ∀ a ∈ p.support, Integrable (fun x => coordinateGaussianDensity (u a) x * f x)) :
    (∫ x, f x ∂finitePMFGaussianMeasure p hp u) =
      ∫ a, (∫ x, f x ∂Measure.pi (fun i => gaussianReal (u a i) 1)) ∂p.toMeasure := by
  simp_rw [integral_coordinateGaussianLaw]
  exact integral_finitePMFGaussianMeasure p hp u f hf

end Vtlean.Finitary
